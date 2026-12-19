import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97228 : Forces 13 101 10 [4,1,0,0,3,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step97229 : Forces 13 101 10 [4,1,9,0,3,7,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step97230 : Forces 13 101 10 [4,1,0,9,3,7,0,0,0,0,6,2] [] Required := by
  refine priced 10005 [(435,p 0x32cb2990730839439c834618830c2),(435,p 0x32caa990730839439c834618828c2),(3043,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step97231 : Forces 13 101 10 [4,1,0,0,3,7,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x32cb2520e250612828f34618830c2),(953,p 0xcaa990838d1c318818c2),(476,p 0xca6990838b1c318818c2),(476,p 0x4a52)] ?_
  decide +kernel

theorem step249569 : Forces 13 101 12 [4,1,0,0,3,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249570 : Forces 13 101 12 [4,1,11,0,3,7,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step249571 : Forces 13 101 12 [4,1,0,11,3,7,0,9,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step249572 : Forces 13 101 12 [4,1,0,0,3,7,11,9,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step346629 : Forces 13 101 13 [4,1,0,0,3,7,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step346630 : Forces 13 101 13 [4,1,12,0,3,7,0,9,11,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a92730939478c41862083102),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step346631 : Forces 13 101 13 [4,1,0,12,3,7,0,9,11,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step402718 : Forces 13 101 14 [4,1,0,0,3,7,12,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402719 : Forces 13 101 14 [4,1,13,0,3,7,12,9,11,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step402720 : Forces 13 101 14 [4,1,0,13,3,7,12,9,11,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step402721 : Forces 13 101 14 [4,1,0,0,3,7,12,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step346632 : Forces 13 101 13 [4,1,0,0,3,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step402718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402719⟩, step402720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346633 : Forces 13 101 13 [4,1,0,0,3,7,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249573 : Forces 13 101 12 [4,1,0,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step346629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346630⟩, step346631⟩, True.intro⟩, True.intro⟩, step346632⟩, True.intro⟩, True.intro⟩, step346633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346634 : Forces 13 101 13 [4,1,0,0,3,7,0,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step346635 : Forces 13 101 13 [4,1,12,0,3,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346636 : Forces 13 101 13 [4,1,0,12,3,7,0,9,0,11,6,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step346637 : Forces 13 101 13 [4,1,0,0,3,7,12,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step402722 : Forces 13 101 14 [4,1,0,0,3,7,0,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step444240 : Forces 13 101 16 [4,1,13,0,3,7,0,9,12,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step444241 : Forces 13 101 16 [4,1,13,15,3,7,0,9,12,11,6,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step444242 : Forces 13 101 16 [4,1,13,0,3,7,15,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step431529 : Forces 13 101 15 [4,1,13,0,3,7,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step444240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444241⟩, True.intro⟩, True.intro⟩, step444242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402723 : Forces 13 101 14 [4,1,13,0,3,7,0,9,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step431529
  decide +kernel

theorem step402724 : Forces 13 101 14 [4,1,0,13,3,7,0,9,12,11,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step402725 : Forces 13 101 14 [4,1,0,0,3,7,13,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step346638 : Forces 13 101 13 [4,1,0,0,3,7,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step402722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402723⟩, step402724⟩, True.intro⟩, True.intro⟩, step402725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249574 : Forces 13 101 12 [4,1,0,0,3,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step346634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346635⟩, step346636⟩, True.intro⟩, True.intro⟩, step346637⟩, True.intro⟩, step346638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163006 : Forces 13 101 11 [4,1,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step249569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249570⟩, step249571⟩, True.intro⟩, True.intro⟩, step249572⟩, True.intro⟩, step249573⟩, step249574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97232 : Forces 13 101 10 [4,1,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step163006
  decide +kernel

theorem step249575 : Forces 13 101 12 [4,1,0,0,3,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step249576 : Forces 13 101 12 [4,1,11,0,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x19314932a92730939478c41862083102),(666,p 0x1929492678e73073942908),(667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step249577 : Forces 13 101 12 [4,1,0,11,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(2500,p 0xa52839ce)] ?_
  decide +kernel

theorem step346639 : Forces 13 101 13 [4,1,0,0,3,7,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step346640 : Forces 13 101 13 [4,1,12,0,3,7,11,0,9,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xc98a495250710830841478c41862082902),(4167,p 0xa5284210)] ?_
  decide +kernel

theorem step346641 : Forces 13 101 13 [4,1,0,12,3,7,11,0,9,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a4992907128309414420834618830c2),(208,p 0x64c524b928389418420a34618830c2)] ?_
  decide +kernel

theorem step346642 : Forces 13 101 13 [4,1,0,0,3,7,11,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step346643 : Forces 13 101 13 [4,1,0,0,3,7,11,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step249578 : Forces 13 101 12 [4,1,0,0,3,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step346639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346640⟩, step346641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346642⟩, True.intro⟩, step346643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346644 : Forces 13 101 13 [4,1,0,0,3,7,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step346645 : Forces 13 101 13 [4,1,12,0,3,7,0,11,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a92730939478c41862083102),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step346646 : Forces 13 101 13 [4,1,0,12,3,7,0,11,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step402726 : Forces 13 101 14 [4,1,0,0,3,7,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402727 : Forces 13 101 14 [4,1,13,0,3,7,12,11,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step402728 : Forces 13 101 14 [4,1,0,13,3,7,12,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step402729 : Forces 13 101 14 [4,1,0,0,3,7,12,11,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step346647 : Forces 13 101 13 [4,1,0,0,3,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step402726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402727⟩, step402728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346648 : Forces 13 101 13 [4,1,0,0,3,7,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249579 : Forces 13 101 12 [4,1,0,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step346644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346645⟩, step346646⟩, True.intro⟩, True.intro⟩, step346647⟩, True.intro⟩, True.intro⟩, step346648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346649 : Forces 13 101 13 [4,1,0,0,3,7,0,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step346650 : Forces 13 101 13 [4,1,12,0,3,7,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346651 : Forces 13 101 13 [4,1,0,12,3,7,0,0,9,11,6,2] [] Required := by
  refine priced 10002 [(667,p 0x32a92730939439c834618830c2),(666,p 0x1344739839ca1c318818c2)] ?_
  decide +kernel

theorem step346652 : Forces 13 101 13 [4,1,0,0,3,7,12,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step402730 : Forces 13 101 14 [4,1,0,0,3,7,0,12,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step402731 : Forces 13 101 14 [4,1,13,0,3,7,0,12,9,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step402732 : Forces 13 101 14 [4,1,0,13,3,7,0,12,9,11,6,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step402733 : Forces 13 101 14 [4,1,0,0,3,7,13,12,9,11,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step346653 : Forces 13 101 13 [4,1,0,0,3,7,0,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step402730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402731⟩, step402732⟩, True.intro⟩, True.intro⟩, step402733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249580 : Forces 13 101 12 [4,1,0,0,3,7,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step346649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346650⟩, step346651⟩, True.intro⟩, True.intro⟩, step346652⟩, step346653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163007 : Forces 13 101 11 [4,1,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249576⟩, step249577⟩, True.intro⟩, True.intro⟩, step249578⟩, step249579⟩, True.intro⟩, step249580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97233 : Forces 13 101 10 [4,1,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step163007
  decide +kernel

theorem step97234 : Forces 13 101 10 [4,1,0,0,3,7,0,0,0,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x154d11ce60e728d1c318818c2),(1,p 0x1344739c58e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step47369 : Forces 13 101 9 [4,1,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97229⟩, step97230⟩, True.intro⟩, True.intro⟩, step97231⟩, step97232⟩, step97233⟩, step97234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20636 : Forces 13 101 8 [4,1,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47369
  decide +kernel

theorem step97235 : Forces 13 101 10 [4,1,0,0,3,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97236 : Forces 13 101 10 [4,1,9,0,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step97237 : Forces 13 101 10 [4,1,0,9,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(741,p 0x32caa4a0e44831439882c518828c2),(370,p 0x154c8420318c)] ?_
  decide +kernel

theorem step163008 : Forces 13 101 11 [4,1,0,0,3,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step163009 : Forces 13 101 11 [4,1,10,0,3,9,7,0,0,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x19653250710830841478a41852082902),(1818,p 0x5d344841c2108),(1818,p 0x174c84202108),(1818,p 0x4c84202108),(1818,p 0x4a52)] ?_
  decide +kernel

theorem step163010 : Forces 13 101 11 [4,1,0,10,3,9,7,0,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step163011 : Forces 13 101 11 [4,1,0,0,3,9,7,10,0,0,6,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step249581 : Forces 13 101 12 [4,1,0,0,3,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step249582 : Forces 13 101 12 [4,1,11,0,3,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step249583 : Forces 13 101 12 [4,1,0,11,3,9,7,0,10,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xc98a4992d0712830941442083c718830c2),(2143,p 0x5294)] ?_
  decide +kernel

theorem step249584 : Forces 13 101 12 [4,1,0,0,3,9,7,11,10,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0x326292314814a39134618828c2),(588,p 0xc94a48b1c318818c2),(589,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step249585 : Forces 13 101 12 [4,1,0,0,3,9,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step163012 : Forces 13 101 11 [4,1,0,0,3,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step249581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249582⟩, step249583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249584⟩, True.intro⟩, step249585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163013 : Forces 13 101 11 [4,1,0,0,3,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step97238 : Forces 13 101 10 [4,1,0,0,3,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step163008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163009⟩, step163010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163011⟩, step163012⟩, step163013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163014 : Forces 13 101 11 [4,1,0,0,3,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step346654 : Forces 13 101 13 [4,1,10,0,3,0,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step346655 : Forces 13 101 13 [4,1,10,12,3,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346656 : Forces 13 101 13 [4,1,10,0,3,12,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402734 : Forces 13 101 14 [4,1,10,0,3,0,7,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402735 : Forces 13 101 14 [4,1,10,13,3,0,7,9,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step402736 : Forces 13 101 14 [4,1,10,0,3,13,7,9,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step402737 : Forces 13 101 14 [4,1,10,0,3,0,7,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step346657 : Forces 13 101 13 [4,1,10,0,3,0,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step402734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402735⟩, True.intro⟩, step402736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402738 : Forces 13 101 14 [4,1,10,0,3,0,7,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step402739 : Forces 13 101 14 [4,1,10,13,3,0,7,9,0,12,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step402740 : Forces 13 101 14 [4,1,10,0,3,13,7,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step431530 : Forces 13 101 15 [4,1,10,0,3,0,7,9,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431531 : Forces 13 101 15 [4,1,10,14,3,0,7,9,13,12,6,2] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step431532 : Forces 13 101 15 [4,1,10,0,3,14,7,9,13,12,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step402741 : Forces 13 101 14 [4,1,10,0,3,0,7,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step431530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431531⟩, True.intro⟩, step431532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346658 : Forces 13 101 13 [4,1,10,0,3,0,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step402738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402739⟩, True.intro⟩, step402740⟩, True.intro⟩, True.intro⟩, step402741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249586 : Forces 13 101 12 [4,1,10,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step346654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346655⟩, True.intro⟩, step346656⟩, True.intro⟩, True.intro⟩, step346657⟩, step346658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163015 : Forces 13 101 11 [4,1,10,0,3,0,7,9,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step249586
  decide +kernel

theorem step163016 : Forces 13 101 11 [4,1,0,10,3,0,7,9,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step163017 : Forces 13 101 11 [4,1,0,0,3,10,7,9,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step249587 : Forces 13 101 12 [4,1,0,0,3,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249588 : Forces 13 101 12 [4,1,11,0,3,0,7,9,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249589 : Forces 13 101 12 [4,1,0,11,3,0,7,9,10,0,6,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step346659 : Forces 13 101 13 [4,1,0,0,3,11,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346660 : Forces 13 101 13 [4,1,12,0,3,11,7,9,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step346661 : Forces 13 101 13 [4,1,0,12,3,11,7,9,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346662 : Forces 13 101 13 [4,1,0,0,3,11,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step249590 : Forces 13 101 12 [4,1,0,0,3,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step346659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346660⟩, step346661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249591 : Forces 13 101 12 [4,1,0,0,3,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163018 : Forces 13 101 11 [4,1,0,0,3,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step249587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249588⟩, step249589⟩, True.intro⟩, step249590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163019 : Forces 13 101 11 [4,1,0,0,3,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step97239 : Forces 13 101 10 [4,1,0,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step163014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163015⟩, step163016⟩, True.intro⟩, step163017⟩, True.intro⟩, True.intro⟩, step163018⟩, step163019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163020 : Forces 13 101 11 [4,1,0,0,3,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step346663 : Forces 13 101 13 [4,1,10,0,3,0,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step346664 : Forces 13 101 13 [4,1,10,12,3,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346665 : Forces 13 101 13 [4,1,10,0,3,12,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402742 : Forces 13 101 14 [4,1,10,0,3,0,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402743 : Forces 13 101 14 [4,1,10,13,3,0,7,12,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step431533 : Forces 13 101 15 [4,1,10,0,3,13,7,12,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431534 : Forces 13 101 15 [4,1,10,14,3,13,7,12,9,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step431535 : Forces 13 101 15 [4,1,10,0,3,13,7,12,9,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step402744 : Forces 13 101 14 [4,1,10,0,3,13,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step431533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402745 : Forces 13 101 14 [4,1,10,0,3,0,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step346666 : Forces 13 101 13 [4,1,10,0,3,0,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step402742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402743⟩, True.intro⟩, step402744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402746 : Forces 13 101 14 [4,1,10,0,3,0,7,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step402747 : Forces 13 101 14 [4,1,10,13,3,0,7,0,9,12,6,2] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step402748 : Forces 13 101 14 [4,1,10,0,3,13,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step402749 : Forces 13 101 14 [4,1,10,0,3,0,7,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346667 : Forces 13 101 13 [4,1,10,0,3,0,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step402746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402747⟩, True.intro⟩, step402748⟩, True.intro⟩, step402749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249592 : Forces 13 101 12 [4,1,10,0,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step346663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346664⟩, True.intro⟩, step346665⟩, True.intro⟩, step346666⟩, True.intro⟩, step346667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163021 : Forces 13 101 11 [4,1,10,0,3,0,7,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step249592
  decide +kernel

theorem step249593 : Forces 13 101 12 [4,1,0,10,3,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step249594 : Forces 13 101 12 [4,1,11,10,3,0,7,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step249595 : Forces 13 101 12 [4,1,0,10,3,11,7,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step249596 : Forces 13 101 12 [4,1,0,10,3,0,7,11,9,0,6,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step346668 : Forces 13 101 13 [4,1,0,10,3,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346669 : Forces 13 101 13 [4,1,12,10,3,0,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346670 : Forces 13 101 13 [4,1,0,10,3,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step346671 : Forces 13 101 13 [4,1,0,10,3,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249597 : Forces 13 101 12 [4,1,0,10,3,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step346668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346669⟩, True.intro⟩, True.intro⟩, step346670⟩, True.intro⟩, step346671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163022 : Forces 13 101 11 [4,1,0,10,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249594⟩, True.intro⟩, True.intro⟩, step249595⟩, True.intro⟩, step249596⟩, True.intro⟩, step249597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249598 : Forces 13 101 12 [4,1,0,0,3,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431536 : Forces 13 101 15 [4,1,11,0,3,10,7,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431537 : Forces 13 101 15 [4,1,11,14,3,10,7,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step444243 : Forces 13 101 16 [4,1,11,0,3,10,7,14,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444244 : Forces 13 101 16 [4,1,11,15,3,10,7,14,9,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step444245 : Forces 13 101 16 [4,1,11,0,3,10,7,14,9,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step431538 : Forces 13 101 15 [4,1,11,0,3,10,7,14,9,0,6,2] [] Required := by
  refine splitGap ?_ step444243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431539 : Forces 13 101 15 [4,1,11,0,3,10,7,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step402750 : Forces 13 101 14 [4,1,11,0,3,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step431536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431538⟩, True.intro⟩, step431539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346672 : Forces 13 101 13 [4,1,11,0,3,10,7,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step402750
  decide +kernel

theorem step249599 : Forces 13 101 12 [4,1,11,0,3,10,7,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step346672
  decide +kernel

theorem step346673 : Forces 13 101 13 [4,1,0,11,3,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346674 : Forces 13 101 13 [4,1,12,11,3,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step346675 : Forces 13 101 13 [4,1,0,11,3,10,7,12,9,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346676 : Forces 13 101 13 [4,1,0,11,3,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step249600 : Forces 13 101 12 [4,1,0,11,3,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step346673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346675⟩, True.intro⟩, step346676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249601 : Forces 13 101 12 [4,1,0,0,3,10,7,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step249602 : Forces 13 101 12 [4,1,0,0,3,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step163023 : Forces 13 101 11 [4,1,0,0,3,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249599⟩, step249600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249601⟩, True.intro⟩, step249602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249603 : Forces 13 101 12 [4,1,0,0,3,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step402751 : Forces 13 101 14 [4,1,11,0,3,0,7,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402752 : Forces 13 101 14 [4,1,11,13,3,0,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step402753 : Forces 13 101 14 [4,1,11,0,3,13,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step402754 : Forces 13 101 14 [4,1,11,0,3,0,7,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step346677 : Forces 13 101 13 [4,1,11,0,3,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step402751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402752⟩, True.intro⟩, step402753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249604 : Forces 13 101 12 [4,1,11,0,3,0,7,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step346677
  decide +kernel

theorem step249605 : Forces 13 101 12 [4,1,0,11,3,0,7,10,9,0,6,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step346678 : Forces 13 101 13 [4,1,0,0,3,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346679 : Forces 13 101 13 [4,1,12,0,3,11,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step346680 : Forces 13 101 13 [4,1,0,12,3,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346681 : Forces 13 101 13 [4,1,0,0,3,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step249606 : Forces 13 101 12 [4,1,0,0,3,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step346678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346679⟩, step346680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249607 : Forces 13 101 12 [4,1,0,0,3,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163024 : Forces 13 101 11 [4,1,0,0,3,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step249603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249604⟩, step249605⟩, True.intro⟩, step249606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249608 : Forces 13 101 12 [4,1,0,0,3,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step249609 : Forces 13 101 12 [4,1,11,0,3,0,7,0,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step346682 : Forces 13 101 13 [4,1,0,11,3,0,7,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346683 : Forces 13 101 13 [4,1,12,11,3,0,7,0,9,10,6,2] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step346684 : Forces 13 101 13 [4,1,0,11,3,12,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step346685 : Forces 13 101 13 [4,1,0,11,3,0,7,12,9,10,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step249610 : Forces 13 101 12 [4,1,0,11,3,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step346682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346683⟩, True.intro⟩, True.intro⟩, step346684⟩, True.intro⟩, step346685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249611 : Forces 13 101 12 [4,1,0,0,3,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step249612 : Forces 13 101 12 [4,1,0,0,3,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step163025 : Forces 13 101 11 [4,1,0,0,3,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step249608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249609⟩, step249610⟩, True.intro⟩, step249611⟩, True.intro⟩, step249612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97240 : Forces 13 101 10 [4,1,0,0,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step163020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163021⟩, step163022⟩, True.intro⟩, step163023⟩, True.intro⟩, step163024⟩, True.intro⟩, step163025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163026 : Forces 13 101 11 [4,1,0,0,3,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step163027 : Forces 13 101 11 [4,1,10,0,3,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step249613 : Forces 13 101 12 [4,1,0,10,3,0,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step249614 : Forces 13 101 12 [4,1,11,10,3,0,7,0,0,9,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step249615 : Forces 13 101 12 [4,1,0,10,3,11,7,0,0,9,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step346686 : Forces 13 101 13 [4,1,0,10,3,0,7,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step346687 : Forces 13 101 13 [4,1,12,10,3,0,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346688 : Forces 13 101 13 [4,1,0,10,3,12,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346689 : Forces 13 101 13 [4,1,0,10,3,0,7,11,12,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step249616 : Forces 13 101 12 [4,1,0,10,3,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step346686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346687⟩, True.intro⟩, True.intro⟩, step346688⟩, True.intro⟩, True.intro⟩, step346689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346690 : Forces 13 101 13 [4,1,0,10,3,0,7,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346691 : Forces 13 101 13 [4,1,12,10,3,0,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346692 : Forces 13 101 13 [4,1,0,10,3,12,7,0,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346693 : Forces 13 101 13 [4,1,0,10,3,0,7,12,11,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step249617 : Forces 13 101 12 [4,1,0,10,3,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step346690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346691⟩, True.intro⟩, True.intro⟩, step346692⟩, True.intro⟩, step346693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163028 : Forces 13 101 11 [4,1,0,10,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step249613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249614⟩, True.intro⟩, True.intro⟩, step249615⟩, True.intro⟩, step249616⟩, step249617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163029 : Forces 13 101 11 [4,1,0,0,3,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step163030 : Forces 13 101 11 [4,1,0,0,3,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249618 : Forces 13 101 12 [4,1,0,0,3,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step249619 : Forces 13 101 12 [4,1,11,0,3,0,7,0,10,9,6,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e3c731458a41852082902),(2222,p 0x26420e3c63142908),(555,p 0x42103463142908)] ?_
  decide +kernel

theorem step346694 : Forces 13 101 13 [4,1,0,11,3,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346695 : Forces 13 101 13 [4,1,12,11,3,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346696 : Forces 13 101 13 [4,1,0,11,3,12,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346697 : Forces 13 101 13 [4,1,0,11,3,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step249620 : Forces 13 101 12 [4,1,0,11,3,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step346694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346695⟩, True.intro⟩, True.intro⟩, step346696⟩, True.intro⟩, step346697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249621 : Forces 13 101 12 [4,1,0,0,3,11,7,0,10,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step249622 : Forces 13 101 12 [4,1,0,0,3,0,7,11,10,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163031 : Forces 13 101 11 [4,1,0,0,3,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step249618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249619⟩, step249620⟩, True.intro⟩, step249621⟩, True.intro⟩, step249622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97241 : Forces 13 101 10 [4,1,0,0,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step163026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163027⟩, step163028⟩, True.intro⟩, step163029⟩, True.intro⟩, step163030⟩, step163031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47370 : Forces 13 101 9 [4,1,0,0,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97236⟩, step97237⟩, True.intro⟩, step97238⟩, True.intro⟩, step97239⟩, step97240⟩, step97241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20637 : Forces 13 101 8 [4,1,0,0,3,0,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47370
  decide +kernel

end Pure13L101
