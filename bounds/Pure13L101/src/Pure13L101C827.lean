import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32114 : Forces 13 101 9 [1,3,0,0,5,0,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step68333 : Forces 13 101 10 [1,3,8,0,5,0,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831478a41852082902),(1,p 0x64c5a862d24d344731468841842082102),(1,p 0x3262d44d13c63142908)] ?_
  decide +kernel

theorem step68334 : Forces 13 101 10 [1,3,8,9,5,0,0,0,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step68335 : Forces 13 101 10 [1,3,8,0,5,9,0,0,6,7,0,2] [] Required := by
  refine priced 9998 [(357,p 0x3262d4316932a94730939478c41862083102),(595,p 0x3262d431692a990730739468a41852082902),(1786,p 0x316b2239ce)] ?_
  decide +kernel

theorem step124730 : Forces 13 101 11 [1,3,8,0,5,0,9,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124731 : Forces 13 101 11 [1,3,8,10,5,0,9,0,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step413760 : Forces 13 101 15 [1,3,8,0,5,10,9,0,6,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step413761 : Forces 13 101 15 [1,3,8,14,5,10,9,0,6,7,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step413762 : Forces 13 101 15 [1,3,8,0,5,10,9,14,6,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a078c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step413763 : Forces 13 101 15 [1,3,8,0,5,10,9,0,6,7,14,2] [] Required := by
  refine priced 9 [(1,p 0xa92838841868a41852082902),(3,p 0x4210)] ?_
  decide +kernel

theorem step368232 : Forces 13 101 14 [1,3,8,0,5,10,9,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step413760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413762⟩, True.intro⟩, True.intro⟩, step413763⟩, True.intro⟩
  decide +kernel

theorem step288458 : Forces 13 101 13 [1,3,8,0,5,10,9,0,6,7,0,2] [] Required := by
  refine advance 8 10 ?_ step368232
  decide +kernel

theorem step198608 : Forces 13 101 12 [1,3,8,0,5,10,9,0,6,7,0,2] [] Required := by
  refine advance 0 3 ?_ step288458
  decide +kernel

theorem step124732 : Forces 13 101 11 [1,3,8,0,5,10,9,0,6,7,0,2] [] Required := by
  refine advance 1 3 ?_ step198608
  decide +kernel

theorem step124733 : Forces 13 101 11 [1,3,8,0,5,0,9,10,6,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124734 : Forces 13 101 11 [1,3,8,0,5,0,9,0,6,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68336 : Forces 13 101 10 [1,3,8,0,5,0,9,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step124730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124731⟩, True.intro⟩, step124732⟩, True.intro⟩, step124733⟩, True.intro⟩, True.intro⟩, step124734⟩, True.intro⟩
  decide +kernel

theorem step68337 : Forces 13 101 10 [1,3,8,0,5,0,0,9,6,7,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step68338 : Forces 13 101 10 [1,3,8,0,5,0,0,0,6,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32115 : Forces 13 101 9 [1,3,8,0,5,0,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step68333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68334⟩, True.intro⟩, step68335⟩, step68336⟩, step68337⟩, True.intro⟩, True.intro⟩, step68338⟩, True.intro⟩
  decide +kernel

theorem step32116 : Forces 13 101 9 [1,3,0,8,5,0,0,0,6,7,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step32117 : Forces 13 101 9 [1,3,0,0,5,8,0,0,6,7,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step68339 : Forces 13 101 10 [1,3,0,0,5,0,8,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68340 : Forces 13 101 10 [1,3,9,0,5,0,8,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step124735 : Forces 13 101 11 [1,3,0,9,5,0,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124736 : Forces 13 101 11 [1,3,10,9,5,0,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step198609 : Forces 13 101 12 [1,3,0,9,5,10,8,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198610 : Forces 13 101 12 [1,3,11,9,5,10,8,0,6,7,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step198611 : Forces 13 101 12 [1,3,0,9,5,10,8,11,6,7,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step198612 : Forces 13 101 12 [1,3,0,9,5,10,8,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step124737 : Forces 13 101 11 [1,3,0,9,5,10,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step198609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198611⟩, True.intro⟩, True.intro⟩, step198612⟩, True.intro⟩
  decide +kernel

theorem step124738 : Forces 13 101 11 [1,3,0,9,5,0,8,10,6,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step198613 : Forces 13 101 12 [1,3,0,9,5,0,8,0,6,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198614 : Forces 13 101 12 [1,3,11,9,5,0,8,0,6,7,10,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step198615 : Forces 13 101 12 [1,3,0,9,5,11,8,0,6,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step198616 : Forces 13 101 12 [1,3,0,9,5,0,8,11,6,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step124739 : Forces 13 101 11 [1,3,0,9,5,0,8,0,6,7,10,2] [] Required := by
  refine splitGap ?_ step198613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198614⟩, True.intro⟩, True.intro⟩, step198615⟩, True.intro⟩, step198616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68341 : Forces 13 101 10 [1,3,0,9,5,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step124735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124736⟩, True.intro⟩, True.intro⟩, step124737⟩, True.intro⟩, step124738⟩, True.intro⟩, True.intro⟩, step124739⟩, True.intro⟩
  decide +kernel

theorem step124740 : Forces 13 101 11 [1,3,0,0,5,9,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124741 : Forces 13 101 11 [1,3,10,0,5,9,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step198617 : Forces 13 101 12 [1,3,0,10,5,9,8,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198618 : Forces 13 101 12 [1,3,11,10,5,9,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198619 : Forces 13 101 12 [1,3,0,10,5,9,8,11,6,7,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step198620 : Forces 13 101 12 [1,3,0,10,5,9,8,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step124742 : Forces 13 101 11 [1,3,0,10,5,9,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step198617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198619⟩, True.intro⟩, True.intro⟩, step198620⟩, True.intro⟩
  decide +kernel

theorem step124743 : Forces 13 101 11 [1,3,0,0,5,9,8,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124744 : Forces 13 101 11 [1,3,0,0,5,9,8,0,6,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step68342 : Forces 13 101 10 [1,3,0,0,5,9,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step124740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124741⟩, step124742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124743⟩, True.intro⟩, True.intro⟩, step124744⟩, True.intro⟩
  decide +kernel

theorem step68343 : Forces 13 101 10 [1,3,0,0,5,0,8,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124745 : Forces 13 101 11 [1,3,0,0,5,0,8,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124746 : Forces 13 101 11 [1,3,10,0,5,0,8,0,6,7,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step288459 : Forces 13 101 13 [1,3,0,10,5,0,8,0,6,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288460 : Forces 13 101 13 [1,3,12,10,5,0,8,0,6,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step413764 : Forces 13 101 15 [1,3,0,10,5,12,8,0,6,7,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413765 : Forces 13 101 15 [1,3,14,10,5,12,8,0,6,7,9,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413766 : Forces 13 101 15 [1,3,0,10,5,12,8,14,6,7,9,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step368233 : Forces 13 101 14 [1,3,0,10,5,12,8,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step413764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288461 : Forces 13 101 13 [1,3,0,10,5,12,8,0,6,7,9,2] [] Required := by
  refine advance 8 10 ?_ step368233
  decide +kernel

theorem step288462 : Forces 13 101 13 [1,3,0,10,5,0,8,12,6,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step198621 : Forces 13 101 12 [1,3,0,10,5,0,8,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step288459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288460⟩, True.intro⟩, True.intro⟩, step288461⟩, True.intro⟩, step288462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124747 : Forces 13 101 11 [1,3,0,10,5,0,8,0,6,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198621
  decide +kernel

theorem step124748 : Forces 13 101 11 [1,3,0,0,5,10,8,0,6,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step124749 : Forces 13 101 11 [1,3,0,0,5,0,8,10,6,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step68344 : Forces 13 101 10 [1,3,0,0,5,0,8,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step124745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124746⟩, step124747⟩, True.intro⟩, step124748⟩, True.intro⟩, step124749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32118 : Forces 13 101 9 [1,3,0,0,5,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step68339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68340⟩, step68341⟩, True.intro⟩, step68342⟩, True.intro⟩, step68343⟩, True.intro⟩, True.intro⟩, step68344⟩, True.intro⟩
  decide +kernel

theorem step32119 : Forces 13 101 9 [1,3,0,0,5,0,0,8,6,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step68345 : Forces 13 101 10 [1,3,0,0,5,0,0,0,6,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step68346 : Forces 13 101 10 [1,3,9,0,5,0,0,0,6,7,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step198622 : Forces 13 101 12 [1,3,0,9,5,0,0,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step198623 : Forces 13 101 12 [1,3,11,9,5,0,0,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step198624 : Forces 13 101 12 [1,3,0,9,5,11,0,0,6,7,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step288463 : Forces 13 101 13 [1,3,0,9,5,0,11,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288464 : Forces 13 101 13 [1,3,12,9,5,0,11,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288465 : Forces 13 101 13 [1,3,0,9,5,12,11,0,6,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step288466 : Forces 13 101 13 [1,3,0,9,5,0,11,12,6,7,8,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step198625 : Forces 13 101 12 [1,3,0,9,5,0,11,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step288463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288464⟩, True.intro⟩, True.intro⟩, step288465⟩, True.intro⟩, step288466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198626 : Forces 13 101 12 [1,3,0,9,5,0,0,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step124750 : Forces 13 101 11 [1,3,0,9,5,0,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step198622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198623⟩, True.intro⟩, True.intro⟩, step198624⟩, step198625⟩, step198626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68347 : Forces 13 101 10 [1,3,0,9,5,0,0,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124750
  decide +kernel

theorem step68348 : Forces 13 101 10 [1,3,0,0,5,9,0,0,6,7,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step198627 : Forces 13 101 12 [1,3,0,0,5,0,9,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198628 : Forces 13 101 12 [1,3,11,0,5,0,9,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step288467 : Forces 13 101 13 [1,3,0,11,5,0,9,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288468 : Forces 13 101 13 [1,3,12,11,5,0,9,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288469 : Forces 13 101 13 [1,3,0,11,5,12,9,0,6,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step288470 : Forces 13 101 13 [1,3,0,11,5,0,9,12,6,7,8,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step198629 : Forces 13 101 12 [1,3,0,11,5,0,9,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step288467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288468⟩, True.intro⟩, True.intro⟩, step288469⟩, True.intro⟩, step288470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198630 : Forces 13 101 12 [1,3,0,0,5,11,9,0,6,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step198631 : Forces 13 101 12 [1,3,0,0,5,0,9,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step124751 : Forces 13 101 11 [1,3,0,0,5,0,9,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step198627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198628⟩, step198629⟩, True.intro⟩, step198630⟩, True.intro⟩, step198631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68349 : Forces 13 101 10 [1,3,0,0,5,0,9,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124751
  decide +kernel

theorem step68350 : Forces 13 101 10 [1,3,0,0,5,0,0,9,6,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32120 : Forces 13 101 9 [1,3,0,0,5,0,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step68345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68346⟩, step68347⟩, True.intro⟩, step68348⟩, step68349⟩, step68350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14425 : Forces 13 101 8 [1,3,0,0,5,0,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step32114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32115⟩, step32116⟩, True.intro⟩, step32117⟩, step32118⟩, step32119⟩, True.intro⟩, True.intro⟩, step32120⟩, True.intro⟩
  decide +kernel

theorem step32121 : Forces 13 101 9 [1,3,0,0,5,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step124752 : Forces 13 101 11 [1,3,8,0,5,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step124753 : Forces 13 101 11 [1,3,8,10,5,0,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step124754 : Forces 13 101 11 [1,3,8,0,5,10,0,0,6,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1931492a88e730739468a41852082902),(2500,p 0x529444739c2108),(1667,p 0x294a2239ce),(2500,p 0x2239ce)] ?_
  decide +kernel

theorem step368234 : Forces 13 101 14 [1,3,8,0,5,0,10,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step368235 : Forces 13 101 14 [1,3,8,13,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step413767 : Forces 13 101 15 [1,3,8,0,5,13,10,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step413768 : Forces 13 101 15 [1,3,8,14,5,13,10,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step436262 : Forces 13 101 16 [1,3,8,0,5,13,10,14,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436263 : Forces 13 101 16 [1,3,8,15,5,13,10,14,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step436264 : Forces 13 101 16 [1,3,8,0,5,13,10,14,6,15,7,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step413769 : Forces 13 101 15 [1,3,8,0,5,13,10,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step436262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413770 : Forces 13 101 15 [1,3,8,0,5,13,10,0,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step368236 : Forces 13 101 14 [1,3,8,0,5,13,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step413767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413769⟩, True.intro⟩, step413770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413771 : Forces 13 101 15 [1,3,8,0,5,0,10,13,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step413772 : Forces 13 101 15 [1,3,8,14,5,0,10,13,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step413773 : Forces 13 101 15 [1,3,8,0,5,14,10,13,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step413774 : Forces 13 101 15 [1,3,8,0,5,0,10,13,6,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step368237 : Forces 13 101 14 [1,3,8,0,5,0,10,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step413771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413772⟩, True.intro⟩, step413773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368238 : Forces 13 101 14 [1,3,8,0,5,0,10,0,6,13,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x2a4a0e3c731468a41852082902),(4445,p 0x8420318c)] ?_
  decide +kernel

theorem step288471 : Forces 13 101 13 [1,3,8,0,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step368234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368235⟩, True.intro⟩, step368236⟩, True.intro⟩, step368237⟩, True.intro⟩, step368238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198632 : Forces 13 101 12 [1,3,8,0,5,0,10,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step288471
  decide +kernel

theorem step124755 : Forces 13 101 11 [1,3,8,0,5,0,10,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step198632
  decide +kernel

theorem step124756 : Forces 13 101 11 [1,3,8,0,5,0,0,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step124757 : Forces 13 101 11 [1,3,8,0,5,0,0,0,6,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step68351 : Forces 13 101 10 [1,3,8,0,5,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step124752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124753⟩, True.intro⟩, step124754⟩, step124755⟩, step124756⟩, True.intro⟩, step124757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32122 : Forces 13 101 9 [1,3,8,0,5,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68351
  decide +kernel

theorem step124758 : Forces 13 101 11 [1,3,0,8,5,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step124759 : Forces 13 101 11 [1,3,10,8,5,0,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step198633 : Forces 13 101 12 [1,3,0,8,5,10,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198634 : Forces 13 101 12 [1,3,11,8,5,10,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step288472 : Forces 13 101 13 [1,3,0,8,5,10,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288473 : Forces 13 101 13 [1,3,12,8,5,10,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288474 : Forces 13 101 13 [1,3,0,8,5,10,11,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step288475 : Forces 13 101 13 [1,3,0,8,5,10,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198635 : Forces 13 101 12 [1,3,0,8,5,10,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288474⟩, True.intro⟩, step288475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288476 : Forces 13 101 13 [1,3,0,8,5,10,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288477 : Forces 13 101 13 [1,3,12,8,5,10,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288478 : Forces 13 101 13 [1,3,0,8,5,10,12,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step413775 : Forces 13 101 15 [1,3,0,8,5,10,0,11,6,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413776 : Forces 13 101 15 [1,3,14,8,5,10,0,11,6,12,7,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step413777 : Forces 13 101 15 [1,3,0,8,5,10,14,11,6,12,7,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step368239 : Forces 13 101 14 [1,3,0,8,5,10,0,11,6,12,7,2] [] Required := by
  refine splitGap ?_ step413775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288479 : Forces 13 101 13 [1,3,0,8,5,10,0,11,6,12,7,2] [] Required := by
  refine advance 3 5 ?_ step368239
  decide +kernel

theorem step198636 : Forces 13 101 12 [1,3,0,8,5,10,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288478⟩, True.intro⟩, True.intro⟩, step288479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288480 : Forces 13 101 13 [1,3,0,8,5,10,0,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step288481 : Forces 13 101 13 [1,3,12,8,5,10,0,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step413778 : Forces 13 101 15 [1,3,0,8,5,10,12,0,6,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413779 : Forces 13 101 15 [1,3,14,8,5,10,12,0,6,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413780 : Forces 13 101 15 [1,3,0,8,5,10,12,14,6,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step368240 : Forces 13 101 14 [1,3,0,8,5,10,12,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step413778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288482 : Forces 13 101 13 [1,3,0,8,5,10,12,0,6,11,7,2] [] Required := by
  refine advance 3 5 ?_ step368240
  decide +kernel

theorem step288483 : Forces 13 101 13 [1,3,0,8,5,10,0,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198637 : Forces 13 101 12 [1,3,0,8,5,10,0,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step288480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288482⟩, step288483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124760 : Forces 13 101 11 [1,3,0,8,5,10,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198635⟩, step198636⟩, True.intro⟩, step198637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198638 : Forces 13 101 12 [1,3,0,8,5,0,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198639 : Forces 13 101 12 [1,3,11,8,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step288484 : Forces 13 101 13 [1,3,0,8,5,11,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288485 : Forces 13 101 13 [1,3,12,8,5,11,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step413781 : Forces 13 101 15 [1,3,0,8,5,11,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413782 : Forces 13 101 15 [1,3,14,8,5,11,10,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413783 : Forces 13 101 15 [1,3,0,8,5,11,10,12,6,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step368241 : Forces 13 101 14 [1,3,0,8,5,11,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step413781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288486 : Forces 13 101 13 [1,3,0,8,5,11,10,12,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step368241
  decide +kernel

theorem step288487 : Forces 13 101 13 [1,3,0,8,5,11,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198640 : Forces 13 101 12 [1,3,0,8,5,11,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288486⟩, True.intro⟩, step288487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288488 : Forces 13 101 13 [1,3,0,8,5,0,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288489 : Forces 13 101 13 [1,3,12,8,5,0,10,11,6,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step288490 : Forces 13 101 13 [1,3,0,8,5,12,10,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step288491 : Forces 13 101 13 [1,3,0,8,5,0,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step198641 : Forces 13 101 12 [1,3,0,8,5,0,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288489⟩, True.intro⟩, True.intro⟩, step288490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288492 : Forces 13 101 13 [1,3,0,8,5,0,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288493 : Forces 13 101 13 [1,3,12,8,5,0,10,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step288494 : Forces 13 101 13 [1,3,0,8,5,12,10,0,6,11,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step288495 : Forces 13 101 13 [1,3,0,8,5,0,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198642 : Forces 13 101 12 [1,3,0,8,5,0,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step288492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288493⟩, True.intro⟩, True.intro⟩, step288494⟩, True.intro⟩, step288495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124761 : Forces 13 101 11 [1,3,0,8,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198639⟩, True.intro⟩, True.intro⟩, step198640⟩, True.intro⟩, step198641⟩, True.intro⟩, step198642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198643 : Forces 13 101 12 [1,3,0,8,5,0,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198644 : Forces 13 101 12 [1,3,11,8,5,0,0,10,6,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step198645 : Forces 13 101 12 [1,3,0,8,5,11,0,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step288496 : Forces 13 101 13 [1,3,0,8,5,0,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288497 : Forces 13 101 13 [1,3,12,8,5,0,11,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413784 : Forces 13 101 15 [1,3,0,8,5,12,11,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413785 : Forces 13 101 15 [1,3,14,8,5,12,11,10,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step413786 : Forces 13 101 15 [1,3,0,8,5,12,11,10,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step368242 : Forces 13 101 14 [1,3,0,8,5,12,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step413784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288498 : Forces 13 101 13 [1,3,0,8,5,12,11,10,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step368242
  decide +kernel

theorem step288499 : Forces 13 101 13 [1,3,0,8,5,0,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step198646 : Forces 13 101 12 [1,3,0,8,5,0,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step288496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288497⟩, True.intro⟩, True.intro⟩, step288498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288500 : Forces 13 101 13 [1,3,0,8,5,0,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step288501 : Forces 13 101 13 [1,3,12,8,5,0,0,10,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step288502 : Forces 13 101 13 [1,3,0,8,5,12,0,10,6,11,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step413787 : Forces 13 101 15 [1,3,0,8,5,0,12,10,6,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413788 : Forces 13 101 15 [1,3,14,8,5,0,12,10,6,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413789 : Forces 13 101 15 [1,3,0,8,5,14,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step368243 : Forces 13 101 14 [1,3,0,8,5,0,12,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step413787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413788⟩, True.intro⟩, True.intro⟩, step413789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288503 : Forces 13 101 13 [1,3,0,8,5,0,12,10,6,11,7,2] [] Required := by
  refine advance 3 5 ?_ step368243
  decide +kernel

theorem step198647 : Forces 13 101 12 [1,3,0,8,5,0,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step288500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288501⟩, True.intro⟩, True.intro⟩, step288502⟩, step288503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124762 : Forces 13 101 11 [1,3,0,8,5,0,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step198643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198644⟩, True.intro⟩, True.intro⟩, step198645⟩, step198646⟩, True.intro⟩, True.intro⟩, step198647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198648 : Forces 13 101 12 [1,3,0,8,5,0,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step198649 : Forces 13 101 12 [1,3,11,8,5,0,0,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step198650 : Forces 13 101 12 [1,3,0,8,5,11,0,0,6,10,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step288504 : Forces 13 101 13 [1,3,0,8,5,0,11,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288505 : Forces 13 101 13 [1,3,12,8,5,0,11,0,6,10,7,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step288506 : Forces 13 101 13 [1,3,0,8,5,12,11,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288507 : Forces 13 101 13 [1,3,0,8,5,0,11,12,6,10,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step198651 : Forces 13 101 12 [1,3,0,8,5,0,11,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step288504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288505⟩, True.intro⟩, True.intro⟩, step288506⟩, True.intro⟩, step288507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198652 : Forces 13 101 12 [1,3,0,8,5,0,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124763 : Forces 13 101 11 [1,3,0,8,5,0,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step198648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198649⟩, True.intro⟩, True.intro⟩, step198650⟩, step198651⟩, step198652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68352 : Forces 13 101 10 [1,3,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step124758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124759⟩, True.intro⟩, True.intro⟩, step124760⟩, step124761⟩, step124762⟩, True.intro⟩, step124763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32123 : Forces 13 101 9 [1,3,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68352
  decide +kernel

theorem step124764 : Forces 13 101 11 [1,3,0,0,5,8,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step124765 : Forces 13 101 11 [1,3,10,0,5,8,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step198653 : Forces 13 101 12 [1,3,0,10,5,8,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198654 : Forces 13 101 12 [1,3,11,10,5,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step288508 : Forces 13 101 13 [1,3,0,10,5,8,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288509 : Forces 13 101 13 [1,3,12,10,5,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288510 : Forces 13 101 13 [1,3,0,10,5,8,11,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step288511 : Forces 13 101 13 [1,3,0,10,5,8,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step198655 : Forces 13 101 12 [1,3,0,10,5,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288510⟩, True.intro⟩, step288511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288512 : Forces 13 101 13 [1,3,0,10,5,8,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288513 : Forces 13 101 13 [1,3,12,10,5,8,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288514 : Forces 13 101 13 [1,3,0,10,5,8,12,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step413790 : Forces 13 101 15 [1,3,0,10,5,8,0,11,6,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413791 : Forces 13 101 15 [1,3,14,10,5,8,0,11,6,12,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step413792 : Forces 13 101 15 [1,3,0,10,5,8,14,11,6,12,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step368244 : Forces 13 101 14 [1,3,0,10,5,8,0,11,6,12,7,2] [] Required := by
  refine splitGap ?_ step413790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288515 : Forces 13 101 13 [1,3,0,10,5,8,0,11,6,12,7,2] [] Required := by
  refine advance 4 6 ?_ step368244
  decide +kernel

theorem step198656 : Forces 13 101 12 [1,3,0,10,5,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288514⟩, True.intro⟩, True.intro⟩, step288515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288516 : Forces 13 101 13 [1,3,0,10,5,8,0,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step288517 : Forces 13 101 13 [1,3,12,10,5,8,0,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step288518 : Forces 13 101 13 [1,3,0,10,5,8,12,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288519 : Forces 13 101 13 [1,3,0,10,5,8,0,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step198657 : Forces 13 101 12 [1,3,0,10,5,8,0,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step288516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288518⟩, step288519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124766 : Forces 13 101 11 [1,3,0,10,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198655⟩, step198656⟩, True.intro⟩, step198657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198658 : Forces 13 101 12 [1,3,0,0,5,8,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step288520 : Forces 13 101 13 [1,3,11,0,5,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step288521 : Forces 13 101 13 [1,3,11,12,5,8,10,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step288522 : Forces 13 101 13 [1,3,11,0,5,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step288523 : Forces 13 101 13 [1,3,11,0,5,8,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step198659 : Forces 13 101 12 [1,3,11,0,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288522⟩, True.intro⟩, step288523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288524 : Forces 13 101 13 [1,3,0,11,5,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288525 : Forces 13 101 13 [1,3,12,11,5,8,10,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step288526 : Forces 13 101 13 [1,3,0,11,5,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step288527 : Forces 13 101 13 [1,3,0,11,5,8,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step198660 : Forces 13 101 12 [1,3,0,11,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288526⟩, True.intro⟩, step288527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288528 : Forces 13 101 13 [1,3,0,0,5,8,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413793 : Forces 13 101 15 [1,3,12,0,5,8,10,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413794 : Forces 13 101 15 [1,3,12,14,5,8,10,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step413795 : Forces 13 101 15 [1,3,12,0,5,8,10,11,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step368245 : Forces 13 101 14 [1,3,12,0,5,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step413793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288529 : Forces 13 101 13 [1,3,12,0,5,8,10,11,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step368245
  decide +kernel

theorem step288530 : Forces 13 101 13 [1,3,0,12,5,8,10,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288531 : Forces 13 101 13 [1,3,0,0,5,8,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step198661 : Forces 13 101 12 [1,3,0,0,5,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288529⟩, step288530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198662 : Forces 13 101 12 [1,3,0,0,5,8,10,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step124767 : Forces 13 101 11 [1,3,0,0,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198659⟩, step198660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198661⟩, True.intro⟩, step198662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198663 : Forces 13 101 12 [1,3,0,0,5,8,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step288532 : Forces 13 101 13 [1,3,11,0,5,8,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step288533 : Forces 13 101 13 [1,3,11,12,5,8,0,10,6,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step449624 : Forces 13 101 18 [1,3,11,0,5,8,12,10,6,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449625 : Forces 13 101 18 [1,3,11,17,5,8,12,10,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step449626 : Forces 13 101 18 [1,3,11,0,5,8,12,10,6,17,7,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step445887 : Forces 13 101 17 [1,3,11,0,5,8,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step449624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436265 : Forces 13 101 16 [1,3,11,0,5,8,12,10,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step445887
  decide +kernel

theorem step413796 : Forces 13 101 15 [1,3,11,0,5,8,12,10,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step436265
  decide +kernel

theorem step368246 : Forces 13 101 14 [1,3,11,0,5,8,12,10,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step413796
  decide +kernel

theorem step288534 : Forces 13 101 13 [1,3,11,0,5,8,12,10,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step368246
  decide +kernel

theorem step288535 : Forces 13 101 13 [1,3,11,0,5,8,0,10,6,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step198664 : Forces 13 101 12 [1,3,11,0,5,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step288532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288533⟩, True.intro⟩, True.intro⟩, step288534⟩, True.intro⟩, True.intro⟩, step288535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198665 : Forces 13 101 12 [1,3,0,11,5,8,0,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step288536 : Forces 13 101 13 [1,3,0,0,5,8,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288537 : Forces 13 101 13 [1,3,12,0,5,8,11,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413797 : Forces 13 101 15 [1,3,0,12,5,8,11,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413798 : Forces 13 101 15 [1,3,14,12,5,8,11,10,6,0,7,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step413799 : Forces 13 101 15 [1,3,0,12,5,8,11,10,6,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step368247 : Forces 13 101 14 [1,3,0,12,5,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step413797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288538 : Forces 13 101 13 [1,3,0,12,5,8,11,10,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step368247
  decide +kernel

theorem step288539 : Forces 13 101 13 [1,3,0,0,5,8,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step198666 : Forces 13 101 12 [1,3,0,0,5,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step288536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288537⟩, step288538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288540 : Forces 13 101 13 [1,3,0,0,5,8,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288541 : Forces 13 101 13 [1,3,12,0,5,8,0,10,6,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288542 : Forces 13 101 13 [1,3,0,12,5,8,0,10,6,11,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step288543 : Forces 13 101 13 [1,3,0,0,5,8,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step198667 : Forces 13 101 12 [1,3,0,0,5,8,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step288540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288541⟩, step288542⟩, True.intro⟩, True.intro⟩, step288543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124768 : Forces 13 101 11 [1,3,0,0,5,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step198663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198664⟩, step198665⟩, True.intro⟩, True.intro⟩, step198666⟩, True.intro⟩, True.intro⟩, step198667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198668 : Forces 13 101 12 [1,3,0,0,5,8,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step198669 : Forces 13 101 12 [1,3,11,0,5,8,0,0,6,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x134473982908),(1,p 0x44739c2908)] ?_
  decide +kernel

theorem step198670 : Forces 13 101 12 [1,3,0,11,5,8,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198671 : Forces 13 101 12 [1,3,0,0,5,8,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step198672 : Forces 13 101 12 [1,3,0,0,5,8,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124769 : Forces 13 101 11 [1,3,0,0,5,8,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step198668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198669⟩, step198670⟩, True.intro⟩, True.intro⟩, step198671⟩, step198672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68353 : Forces 13 101 10 [1,3,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step124764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124765⟩, step124766⟩, True.intro⟩, True.intro⟩, step124767⟩, step124768⟩, True.intro⟩, step124769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32124 : Forces 13 101 9 [1,3,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68353
  decide +kernel

end Pure13L101
