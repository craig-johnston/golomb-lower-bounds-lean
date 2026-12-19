import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40238 : Forces 13 101 9 [1,5,0,0,4,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83682 : Forces 13 101 10 [1,5,8,0,4,0,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83683 : Forces 13 101 10 [1,5,8,9,4,0,7,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step83684 : Forces 13 101 10 [1,5,8,0,4,9,7,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83685 : Forces 13 101 10 [1,5,8,0,4,0,7,9,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step144663 : Forces 13 101 11 [1,5,8,0,4,0,7,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step144664 : Forces 13 101 11 [1,5,8,10,4,0,7,0,3,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step144665 : Forces 13 101 11 [1,5,8,0,4,10,7,0,3,9,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step144666 : Forces 13 101 11 [1,5,8,0,4,0,7,10,3,9,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144667 : Forces 13 101 11 [1,5,8,0,4,0,7,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83686 : Forces 13 101 10 [1,5,8,0,4,0,7,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144664⟩, True.intro⟩, step144665⟩, True.intro⟩, step144666⟩, True.intro⟩, True.intro⟩, step144667⟩, True.intro⟩
  decide +kernel

theorem step144668 : Forces 13 101 11 [1,5,8,0,4,0,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144669 : Forces 13 101 11 [1,5,8,10,4,0,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step144670 : Forces 13 101 11 [1,5,8,0,4,10,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step144671 : Forces 13 101 11 [1,5,8,0,4,0,7,10,3,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144672 : Forces 13 101 11 [1,5,8,0,4,0,7,0,3,10,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83687 : Forces 13 101 10 [1,5,8,0,4,0,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144669⟩, True.intro⟩, step144670⟩, True.intro⟩, step144671⟩, True.intro⟩, step144672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40239 : Forces 13 101 9 [1,5,8,0,4,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83683⟩, True.intro⟩, step83684⟩, True.intro⟩, step83685⟩, True.intro⟩, step83686⟩, step83687⟩, True.intro⟩
  decide +kernel

theorem step40240 : Forces 13 101 9 [1,5,0,8,4,0,7,0,3,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314932520e4c9314398834518828c2),(1,p 0x65931492a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step83688 : Forces 13 101 10 [1,5,0,0,4,8,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83689 : Forces 13 101 10 [1,5,9,0,4,8,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step83690 : Forces 13 101 10 [1,5,0,9,4,8,7,0,3,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x1964c524c9483894184a0a34618830c2),(834,p 0xcaa5292)] ?_
  decide +kernel

theorem step83691 : Forces 13 101 10 [1,5,0,0,4,8,7,9,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83692 : Forces 13 101 10 [1,5,0,0,4,8,7,0,3,9,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step144673 : Forces 13 101 11 [1,5,0,0,4,8,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144674 : Forces 13 101 11 [1,5,10,0,4,8,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step144675 : Forces 13 101 11 [1,5,0,10,4,8,7,0,3,0,9,2] [] Required := by
  refine priced 10002 [(278,p 0xc98a499310714830a4144a083c718838c2),(833,p 0x32629254941c420c2c418820c2),(139,p 0x2a5292)] ?_
  decide +kernel

theorem step144676 : Forces 13 101 11 [1,5,0,0,4,8,7,10,3,0,9,2] [] Required := by
  refine priced 9999 [(159,p 0x64c52462902d4714a30f2c518828c2),(793,p 0x19314918a40f2c518828c2),(477,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step144677 : Forces 13 101 11 [1,5,0,0,4,8,7,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step83693 : Forces 13 101 10 [1,5,0,0,4,8,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144674⟩, step144675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144676⟩, True.intro⟩, step144677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40241 : Forces 13 101 9 [1,5,0,0,4,8,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83689⟩, step83690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83691⟩, True.intro⟩, step83692⟩, step83693⟩, True.intro⟩
  decide +kernel

theorem step40242 : Forces 13 101 9 [1,5,0,0,4,0,7,8,3,0,0,2] [] Required := by
  refine priced 10001 [(130,p 0x659314918a40a51c992628f34518828c2),(779,p 0x659314918a40a51c992628d2c518828c2),(130,p 0x32c98a48a520992628d2c518828c2),(130,p 0xc5ac78c628b24318818c2)] ?_
  decide +kernel

theorem step83694 : Forces 13 101 10 [1,5,0,0,4,0,7,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step144678 : Forces 13 101 11 [1,5,9,0,4,0,7,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step144679 : Forces 13 101 11 [1,5,9,10,4,0,7,0,3,8,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step144680 : Forces 13 101 11 [1,5,9,0,4,10,7,0,3,8,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144681 : Forces 13 101 11 [1,5,9,0,4,0,7,10,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step144682 : Forces 13 101 11 [1,5,9,0,4,0,7,0,3,8,10,2] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step83695 : Forces 13 101 10 [1,5,9,0,4,0,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144679⟩, True.intro⟩, step144680⟩, True.intro⟩, step144681⟩, True.intro⟩, True.intro⟩, step144682⟩, True.intro⟩
  decide +kernel

theorem step83696 : Forces 13 101 10 [1,5,0,9,4,0,7,0,3,8,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932520e4c731439882c518828c2),(667,p 0x3262d431692a520e44731439882c418820c2),(333,p 0x3262d431692a520e3c731439882c418820c2),(667,p 0xc5ac318c)] ?_
  decide +kernel

theorem step144683 : Forces 13 101 11 [1,5,0,0,4,9,7,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144684 : Forces 13 101 11 [1,5,10,0,4,9,7,0,3,8,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144685 : Forces 13 101 11 [1,5,0,10,4,9,7,0,3,8,0,2] [] Required := by
  refine priced 10000 [(500,p 0x64c5a862d264a41c4a0c34518828c2),(333,p 0x3262d431692a4a0e2c418820c2),(667,p 0x3262d431692a4a0e24318818c2)] ?_
  decide +kernel

theorem step144686 : Forces 13 101 11 [1,5,0,0,4,9,7,10,3,8,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144687 : Forces 13 101 11 [1,5,0,0,4,9,7,0,3,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step83697 : Forces 13 101 10 [1,5,0,0,4,9,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144684⟩, step144685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144686⟩, True.intro⟩, True.intro⟩, step144687⟩, True.intro⟩
  decide +kernel

theorem step83698 : Forces 13 101 10 [1,5,0,0,4,0,7,9,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83699 : Forces 13 101 10 [1,5,0,0,4,0,7,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40243 : Forces 13 101 9 [1,5,0,0,4,0,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83695⟩, step83696⟩, True.intro⟩, step83697⟩, True.intro⟩, step83698⟩, True.intro⟩, True.intro⟩, step83699⟩, True.intro⟩
  decide +kernel

theorem step83700 : Forces 13 101 10 [1,5,0,0,4,0,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223111 : Forces 13 101 12 [1,5,9,0,4,0,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223112 : Forces 13 101 12 [1,5,9,11,4,0,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step223113 : Forces 13 101 12 [1,5,9,0,4,11,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step223114 : Forces 13 101 12 [1,5,9,0,4,0,7,11,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223115 : Forces 13 101 12 [1,5,9,0,4,0,7,0,3,11,8,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144688 : Forces 13 101 11 [1,5,9,0,4,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223112⟩, True.intro⟩, step223113⟩, True.intro⟩, step223114⟩, True.intro⟩, step223115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83701 : Forces 13 101 10 [1,5,9,0,4,0,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144688
  decide +kernel

theorem step223116 : Forces 13 101 12 [1,5,0,9,4,0,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223117 : Forces 13 101 12 [1,5,11,9,4,0,7,0,3,0,8,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316614 : Forces 13 101 13 [1,5,0,9,4,11,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316615 : Forces 13 101 13 [1,5,12,9,4,11,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step316616 : Forces 13 101 13 [1,5,0,9,4,11,7,12,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316617 : Forces 13 101 13 [1,5,0,9,4,11,7,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step223118 : Forces 13 101 12 [1,5,0,9,4,11,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316616⟩, True.intro⟩, step316617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223119 : Forces 13 101 12 [1,5,0,9,4,0,7,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step316618 : Forces 13 101 13 [1,5,0,9,4,0,7,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316619 : Forces 13 101 13 [1,5,12,9,4,0,7,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316620 : Forces 13 101 13 [1,5,0,9,4,12,7,0,3,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step316621 : Forces 13 101 13 [1,5,0,9,4,0,7,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step223120 : Forces 13 101 12 [1,5,0,9,4,0,7,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step316618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316619⟩, True.intro⟩, True.intro⟩, step316620⟩, True.intro⟩, step316621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144689 : Forces 13 101 11 [1,5,0,9,4,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223117⟩, True.intro⟩, True.intro⟩, step223118⟩, True.intro⟩, step223119⟩, True.intro⟩, step223120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83702 : Forces 13 101 10 [1,5,0,9,4,0,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144689
  decide +kernel

theorem step223121 : Forces 13 101 12 [1,5,0,0,4,9,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223122 : Forces 13 101 12 [1,5,11,0,4,9,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step316622 : Forces 13 101 13 [1,5,0,11,4,9,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316623 : Forces 13 101 13 [1,5,12,11,4,9,7,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step316624 : Forces 13 101 13 [1,5,0,11,4,9,7,12,3,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step316625 : Forces 13 101 13 [1,5,0,11,4,9,7,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223123 : Forces 13 101 12 [1,5,0,11,4,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316624⟩, True.intro⟩, step316625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223124 : Forces 13 101 12 [1,5,0,0,4,9,7,11,3,0,8,2] [] Required := by
  refine priced 10002 [(448,p 0xc98a48c520628e314614a2933c718838c2),(149,p 0x3262922d4814a38f2c418820c2),(746,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step223125 : Forces 13 101 12 [1,5,0,0,4,9,7,0,3,11,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x992838d1c318818c2),(1666,p 0x12840d1c318818c2)] ?_
  decide +kernel

theorem step144690 : Forces 13 101 11 [1,5,0,0,4,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223122⟩, step223123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223124⟩, True.intro⟩, step223125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83703 : Forces 13 101 10 [1,5,0,0,4,9,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144690
  decide +kernel

theorem step83704 : Forces 13 101 10 [1,5,0,0,4,0,7,9,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step83705 : Forces 13 101 10 [1,5,0,0,4,0,7,0,3,9,8,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step40244 : Forces 13 101 9 [1,5,0,0,4,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83701⟩, step83702⟩, True.intro⟩, step83703⟩, True.intro⟩, step83704⟩, True.intro⟩, step83705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18142 : Forces 13 101 8 [1,5,0,0,4,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40239⟩, step40240⟩, True.intro⟩, step40241⟩, True.intro⟩, step40242⟩, True.intro⟩, step40243⟩, step40244⟩, True.intro⟩
  decide +kernel

theorem step18143 : Forces 13 101 8 [1,5,0,0,4,0,0,7,3,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2629231482a992628d34618830c2),(667,p 0xcb2629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step40245 : Forces 13 101 9 [1,5,0,0,4,0,0,0,3,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40246 : Forces 13 101 9 [1,5,8,0,4,0,0,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265554931478c41862083102),(885,p 0x64c5a862d25533c731458a41842082102),(208,p 0x19316a18b4954cf1cc5162106),(469,p 0x316b2279a318a),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step40247 : Forces 13 101 9 [1,5,0,8,4,0,0,0,3,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d26554c7314398834518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step40248 : Forces 13 101 9 [1,5,0,0,4,8,0,0,3,7,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d254f1ce60e728d24318818c2),(294,p 0x64c5a862d254f1ce60e728b1c318818c2),(295,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step83706 : Forces 13 101 10 [1,5,0,0,4,0,8,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83707 : Forces 13 101 10 [1,5,9,0,4,0,8,0,3,7,0,2] [] Required := by
  refine priced 10006 [(313,p 0x3262d4316932520e4c931478c41852082902),(703,p 0x3262d431692a4a0e3c731468a41842082102),(547,p 0xc98b50c5a4a92838f1cc5162106)] ?_
  decide +kernel

theorem step83708 : Forces 13 101 10 [1,5,0,9,4,0,8,0,3,7,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932520e4c731439882c518828c2),(667,p 0x3262d431692a520e44731439882c418820c2),(333,p 0x3262d431692a520e3c731439882c418820c2),(667,p 0xc5ac318c)] ?_
  decide +kernel

theorem step83709 : Forces 13 101 10 [1,5,0,0,4,9,8,0,3,7,0,2] [] Required := by
  refine priced 10002 [(484,p 0x3262d4316932520e290612828f34618830c2),(161,p 0x3262d4316932520e250612828f34518828c2),(161,p 0xc98b50c5a4990838d24318818c2),(646,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step83710 : Forces 13 101 10 [1,5,0,0,4,0,8,9,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83711 : Forces 13 101 10 [1,5,0,0,4,0,8,0,3,7,9,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step40249 : Forces 13 101 9 [1,5,0,0,4,0,8,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83707⟩, step83708⟩, True.intro⟩, step83709⟩, True.intro⟩, step83710⟩, True.intro⟩, True.intro⟩, step83711⟩, True.intro⟩
  decide +kernel

theorem step40250 : Forces 13 101 9 [1,5,0,0,4,0,0,8,3,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step40251 : Forces 13 101 9 [1,5,0,0,4,0,0,0,3,7,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18144 : Forces 13 101 8 [1,5,0,0,4,0,0,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step40245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40246⟩, step40247⟩, True.intro⟩, step40248⟩, step40249⟩, step40250⟩, True.intro⟩, True.intro⟩, step40251⟩, True.intro⟩
  decide +kernel

end Pure13L101
