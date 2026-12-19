import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97242 : Forces 13 101 10 [4,1,0,0,3,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97243 : Forces 13 101 10 [4,1,9,0,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98941344831468a41852082902),(555,p 0x32c94941344831468a41852082902),(1111,p 0x5494a479a318a),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step97244 : Forces 13 101 10 [4,1,0,9,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step163032 : Forces 13 101 11 [4,1,0,0,3,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163033 : Forces 13 101 11 [4,1,10,0,3,9,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0992730939478c41862083102),(555,p 0x2e4a523c73982108),(1667,p 0xb92948739c2108),(555,p 0xa92948739c2108),(1111,p 0x94a439ce)] ?_
  decide +kernel

theorem step163034 : Forces 13 101 11 [4,1,0,10,3,9,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249623 : Forces 13 101 12 [4,1,0,0,3,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step249624 : Forces 13 101 12 [4,1,11,0,3,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249625 : Forces 13 101 12 [4,1,0,11,3,9,10,7,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step402755 : Forces 13 101 14 [4,1,0,0,3,9,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402756 : Forces 13 101 14 [4,1,13,0,3,9,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step402757 : Forces 13 101 14 [4,1,0,13,3,9,10,7,11,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step402758 : Forces 13 101 14 [4,1,0,0,3,9,10,7,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step346698 : Forces 13 101 13 [4,1,0,0,3,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step402755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402756⟩, step402757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249626 : Forces 13 101 12 [4,1,0,0,3,9,10,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346698
  decide +kernel

theorem step249627 : Forces 13 101 12 [4,1,0,0,3,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163035 : Forces 13 101 11 [4,1,0,0,3,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249624⟩, step249625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249626⟩, step249627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249628 : Forces 13 101 12 [4,1,0,0,3,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249629 : Forces 13 101 12 [4,1,11,0,3,9,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249630 : Forces 13 101 12 [4,1,0,11,3,9,0,7,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839439c834618830c2),(2500,p 0xa52839ce)] ?_
  decide +kernel

theorem step402759 : Forces 13 101 14 [4,1,0,0,3,9,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402760 : Forces 13 101 14 [4,1,13,0,3,9,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step402761 : Forces 13 101 14 [4,1,0,13,3,9,11,7,10,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step402762 : Forces 13 101 14 [4,1,0,0,3,9,11,7,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step346699 : Forces 13 101 13 [4,1,0,0,3,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step402759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402760⟩, step402761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249631 : Forces 13 101 12 [4,1,0,0,3,9,11,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346699
  decide +kernel

theorem step249632 : Forces 13 101 12 [4,1,0,0,3,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163036 : Forces 13 101 11 [4,1,0,0,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step249628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249629⟩, step249630⟩, True.intro⟩, True.intro⟩, step249631⟩, True.intro⟩, True.intro⟩, step249632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249633 : Forces 13 101 12 [4,1,0,0,3,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249634 : Forces 13 101 12 [4,1,11,0,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step249635 : Forces 13 101 12 [4,1,0,11,3,9,0,7,0,10,6,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step249636 : Forces 13 101 12 [4,1,0,0,3,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step249637 : Forces 13 101 12 [4,1,0,0,3,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step163037 : Forces 13 101 11 [4,1,0,0,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step249633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249634⟩, step249635⟩, True.intro⟩, True.intro⟩, step249636⟩, True.intro⟩, step249637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97245 : Forces 13 101 10 [4,1,0,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163033⟩, step163034⟩, True.intro⟩, True.intro⟩, step163035⟩, True.intro⟩, step163036⟩, step163037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163038 : Forces 13 101 11 [4,1,0,0,3,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step346700 : Forces 13 101 13 [4,1,10,0,3,0,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step346701 : Forces 13 101 13 [4,1,10,12,3,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346702 : Forces 13 101 13 [4,1,10,0,3,12,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402763 : Forces 13 101 14 [4,1,10,0,3,0,9,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402764 : Forces 13 101 14 [4,1,10,13,3,0,9,7,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step402765 : Forces 13 101 14 [4,1,10,0,3,13,9,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step402766 : Forces 13 101 14 [4,1,10,0,3,0,9,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step346703 : Forces 13 101 13 [4,1,10,0,3,0,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step402763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402764⟩, True.intro⟩, step402765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346704 : Forces 13 101 13 [4,1,10,0,3,0,9,7,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step249638 : Forces 13 101 12 [4,1,10,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step346700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346701⟩, True.intro⟩, step346702⟩, True.intro⟩, True.intro⟩, step346703⟩, step346704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163039 : Forces 13 101 11 [4,1,10,0,3,0,9,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step249638
  decide +kernel

theorem step163040 : Forces 13 101 11 [4,1,0,10,3,0,9,7,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step249639 : Forces 13 101 12 [4,1,0,0,3,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step249640 : Forces 13 101 12 [4,1,11,0,3,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249641 : Forces 13 101 12 [4,1,0,11,3,10,9,7,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step346705 : Forces 13 101 13 [4,1,0,0,3,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346706 : Forces 13 101 13 [4,1,12,0,3,10,9,7,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346707 : Forces 13 101 13 [4,1,0,12,3,10,9,7,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346708 : Forces 13 101 13 [4,1,0,0,3,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249642 : Forces 13 101 12 [4,1,0,0,3,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step346705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346706⟩, step346707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249643 : Forces 13 101 12 [4,1,0,0,3,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163041 : Forces 13 101 11 [4,1,0,0,3,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249640⟩, step249641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249642⟩, step249643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249644 : Forces 13 101 12 [4,1,0,0,3,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249645 : Forces 13 101 12 [4,1,11,0,3,0,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249646 : Forces 13 101 12 [4,1,0,11,3,0,9,7,10,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step346709 : Forces 13 101 13 [4,1,0,0,3,11,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346710 : Forces 13 101 13 [4,1,12,0,3,11,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346711 : Forces 13 101 13 [4,1,0,12,3,11,9,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346712 : Forces 13 101 13 [4,1,0,0,3,11,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step249647 : Forces 13 101 12 [4,1,0,0,3,11,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step346709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346710⟩, step346711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249648 : Forces 13 101 12 [4,1,0,0,3,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163042 : Forces 13 101 11 [4,1,0,0,3,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step249644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249645⟩, step249646⟩, True.intro⟩, step249647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163043 : Forces 13 101 11 [4,1,0,0,3,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step97246 : Forces 13 101 10 [4,1,0,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163039⟩, step163040⟩, True.intro⟩, step163041⟩, True.intro⟩, True.intro⟩, step163042⟩, step163043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163044 : Forces 13 101 11 [4,1,0,0,3,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step163045 : Forces 13 101 11 [4,1,10,0,3,0,0,7,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step163046 : Forces 13 101 11 [4,1,0,10,3,0,0,7,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step249649 : Forces 13 101 12 [4,1,0,0,3,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249650 : Forces 13 101 12 [4,1,11,0,3,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step249651 : Forces 13 101 12 [4,1,0,11,3,10,0,7,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step249652 : Forces 13 101 12 [4,1,0,0,3,10,11,7,9,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step249653 : Forces 13 101 12 [4,1,0,0,3,10,0,7,9,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step163047 : Forces 13 101 11 [4,1,0,0,3,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step249649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249650⟩, step249651⟩, True.intro⟩, True.intro⟩, step249652⟩, True.intro⟩, True.intro⟩, step249653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249654 : Forces 13 101 12 [4,1,0,0,3,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249655 : Forces 13 101 12 [4,1,11,0,3,0,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step249656 : Forces 13 101 12 [4,1,0,11,3,0,10,7,9,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step249657 : Forces 13 101 12 [4,1,0,0,3,11,10,7,9,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step249658 : Forces 13 101 12 [4,1,0,0,3,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step163048 : Forces 13 101 11 [4,1,0,0,3,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step249654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249655⟩, step249656⟩, True.intro⟩, step249657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163049 : Forces 13 101 11 [4,1,0,0,3,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step97247 : Forces 13 101 10 [4,1,0,0,3,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step163044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163045⟩, step163046⟩, True.intro⟩, step163047⟩, step163048⟩, True.intro⟩, True.intro⟩, step163049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163050 : Forces 13 101 11 [4,1,0,0,3,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163051 : Forces 13 101 11 [4,1,10,0,3,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step163052 : Forces 13 101 11 [4,1,0,10,3,0,0,7,0,9,6,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step249659 : Forces 13 101 12 [4,1,0,0,3,10,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249660 : Forces 13 101 12 [4,1,11,0,3,10,0,7,0,9,6,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0a90730839468c41862082902),(357,p 0xa92940839c2108),(1786,p 0x12948839c2108)] ?_
  decide +kernel

theorem step249661 : Forces 13 101 12 [4,1,0,11,3,10,0,7,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step346713 : Forces 13 101 13 [4,1,0,0,3,10,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step346714 : Forces 13 101 13 [4,1,12,0,3,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346715 : Forces 13 101 13 [4,1,0,12,3,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step346716 : Forces 13 101 13 [4,1,0,0,3,10,11,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step249662 : Forces 13 101 12 [4,1,0,0,3,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step346713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346714⟩, step346715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346717 : Forces 13 101 13 [4,1,0,0,3,10,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step346718 : Forces 13 101 13 [4,1,12,0,3,10,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346719 : Forces 13 101 13 [4,1,0,12,3,10,0,7,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step346720 : Forces 13 101 13 [4,1,0,0,3,10,12,7,11,9,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1134618828c2),(1177,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step249663 : Forces 13 101 12 [4,1,0,0,3,10,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step346717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346718⟩, step346719⟩, True.intro⟩, True.intro⟩, step346720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163053 : Forces 13 101 11 [4,1,0,0,3,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step249659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249660⟩, step249661⟩, True.intro⟩, True.intro⟩, step249662⟩, True.intro⟩, step249663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163054 : Forces 13 101 11 [4,1,0,0,3,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step163055 : Forces 13 101 11 [4,1,0,0,3,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step97248 : Forces 13 101 10 [4,1,0,0,3,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163051⟩, step163052⟩, True.intro⟩, step163053⟩, step163054⟩, True.intro⟩, step163055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47371 : Forces 13 101 9 [4,1,0,0,3,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step97242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97243⟩, step97244⟩, True.intro⟩, step97245⟩, step97246⟩, True.intro⟩, step97247⟩, step97248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20638 : Forces 13 101 8 [4,1,0,0,3,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47371
  decide +kernel

end Pure13L101
