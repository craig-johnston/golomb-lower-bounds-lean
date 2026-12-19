import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97249 : Forces 13 101 10 [4,1,0,0,3,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step97250 : Forces 13 101 10 [4,1,9,0,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x32629255344731468a41852082902),(1,p 0x14a5113c63182108),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step97251 : Forces 13 101 10 [4,1,0,9,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(889,p 0x3262926534c831439882c518828c2),(222,p 0x3262925533c731439882c518828c2),(333,p 0xa52879a318a)] ?_
  decide +kernel

theorem step163056 : Forces 13 101 11 [4,1,0,0,3,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step163057 : Forces 13 101 11 [4,1,10,0,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314932992730839478c41862083102),(715,p 0x529444739c2108),(2142,p 0x294a2239ce),(715,p 0xa52839ce)] ?_
  decide +kernel

theorem step163058 : Forces 13 101 11 [4,1,0,10,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314932992730839439c834618828c2),(1,p 0x1931492a990730739439c82c518828c2),(4,p 0x294a2239ce)] ?_
  decide +kernel

theorem step249664 : Forces 13 101 12 [4,1,0,0,3,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step249665 : Forces 13 101 12 [4,1,11,0,3,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249666 : Forces 13 101 12 [4,1,0,11,3,9,10,0,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step402767 : Forces 13 101 14 [4,1,0,0,3,9,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402768 : Forces 13 101 14 [4,1,13,0,3,9,10,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step402769 : Forces 13 101 14 [4,1,0,13,3,9,10,11,7,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step402770 : Forces 13 101 14 [4,1,0,0,3,9,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step346721 : Forces 13 101 13 [4,1,0,0,3,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step402767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402768⟩, step402769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249667 : Forces 13 101 12 [4,1,0,0,3,9,10,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346721
  decide +kernel

theorem step249668 : Forces 13 101 12 [4,1,0,0,3,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163059 : Forces 13 101 11 [4,1,0,0,3,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249665⟩, step249666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249667⟩, True.intro⟩, step249668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249669 : Forces 13 101 12 [4,1,0,0,3,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249670 : Forces 13 101 12 [4,1,11,0,3,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249671 : Forces 13 101 12 [4,1,0,11,3,9,0,10,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839439c834618830c2),(2500,p 0xa52839ce)] ?_
  decide +kernel

theorem step402771 : Forces 13 101 14 [4,1,0,0,3,9,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402772 : Forces 13 101 14 [4,1,13,0,3,9,11,10,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78c41862082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step402773 : Forces 13 101 14 [4,1,0,13,3,9,11,10,7,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step402774 : Forces 13 101 14 [4,1,0,0,3,9,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step346722 : Forces 13 101 13 [4,1,0,0,3,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step402771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402772⟩, step402773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249672 : Forces 13 101 12 [4,1,0,0,3,9,11,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346722
  decide +kernel

theorem step249673 : Forces 13 101 12 [4,1,0,0,3,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163060 : Forces 13 101 11 [4,1,0,0,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step249669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249670⟩, step249671⟩, True.intro⟩, True.intro⟩, step249672⟩, True.intro⟩, True.intro⟩, step249673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163061 : Forces 13 101 11 [4,1,0,0,3,9,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step97252 : Forces 13 101 10 [4,1,0,0,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163057⟩, step163058⟩, True.intro⟩, True.intro⟩, step163059⟩, step163060⟩, True.intro⟩, step163061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163062 : Forces 13 101 11 [4,1,0,0,3,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step346723 : Forces 13 101 13 [4,1,10,0,3,0,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step346724 : Forces 13 101 13 [4,1,10,12,3,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346725 : Forces 13 101 13 [4,1,10,0,3,12,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402775 : Forces 13 101 14 [4,1,10,0,3,0,9,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402776 : Forces 13 101 14 [4,1,10,13,3,0,9,12,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step431540 : Forces 13 101 15 [4,1,10,0,3,13,9,12,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431541 : Forces 13 101 15 [4,1,10,14,3,13,9,12,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step431542 : Forces 13 101 15 [4,1,10,0,3,13,9,12,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step402777 : Forces 13 101 14 [4,1,10,0,3,13,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step431540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402778 : Forces 13 101 14 [4,1,10,0,3,0,9,12,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step346726 : Forces 13 101 13 [4,1,10,0,3,0,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step402775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402776⟩, True.intro⟩, step402777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402779 : Forces 13 101 14 [4,1,10,0,3,0,9,0,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step402780 : Forces 13 101 14 [4,1,10,13,3,0,9,0,7,12,6,2] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step402781 : Forces 13 101 14 [4,1,10,0,3,13,9,0,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step402782 : Forces 13 101 14 [4,1,10,0,3,0,9,13,7,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step346727 : Forces 13 101 13 [4,1,10,0,3,0,9,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step402779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402780⟩, True.intro⟩, step402781⟩, True.intro⟩, step402782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249674 : Forces 13 101 12 [4,1,10,0,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step346723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346724⟩, True.intro⟩, step346725⟩, True.intro⟩, step346726⟩, True.intro⟩, step346727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163063 : Forces 13 101 11 [4,1,10,0,3,0,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step249674
  decide +kernel

theorem step249675 : Forces 13 101 12 [4,1,0,10,3,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step249676 : Forces 13 101 12 [4,1,11,10,3,0,9,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step346728 : Forces 13 101 13 [4,1,0,10,3,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346729 : Forces 13 101 13 [4,1,12,10,3,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step346730 : Forces 13 101 13 [4,1,0,10,3,11,9,12,7,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346731 : Forces 13 101 13 [4,1,0,10,3,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step249677 : Forces 13 101 12 [4,1,0,10,3,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step346728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346730⟩, True.intro⟩, step346731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249678 : Forces 13 101 12 [4,1,0,10,3,0,9,11,7,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step346732 : Forces 13 101 13 [4,1,0,10,3,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346733 : Forces 13 101 13 [4,1,12,10,3,0,9,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346734 : Forces 13 101 13 [4,1,0,10,3,12,9,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step346735 : Forces 13 101 13 [4,1,0,10,3,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step249679 : Forces 13 101 12 [4,1,0,10,3,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step346732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346733⟩, True.intro⟩, True.intro⟩, step346734⟩, True.intro⟩, step346735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163064 : Forces 13 101 11 [4,1,0,10,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249676⟩, True.intro⟩, True.intro⟩, step249677⟩, True.intro⟩, step249678⟩, True.intro⟩, step249679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249680 : Forces 13 101 12 [4,1,0,0,3,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431543 : Forces 13 101 15 [4,1,11,0,3,10,9,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431544 : Forces 13 101 15 [4,1,11,14,3,10,9,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444246 : Forces 13 101 16 [4,1,11,0,3,10,9,14,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444247 : Forces 13 101 16 [4,1,11,15,3,10,9,14,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step444248 : Forces 13 101 16 [4,1,11,0,3,10,9,14,7,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step431545 : Forces 13 101 15 [4,1,11,0,3,10,9,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step444246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431546 : Forces 13 101 15 [4,1,11,0,3,10,9,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step402783 : Forces 13 101 14 [4,1,11,0,3,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step431543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431545⟩, True.intro⟩, step431546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346736 : Forces 13 101 13 [4,1,11,0,3,10,9,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step402783
  decide +kernel

theorem step249681 : Forces 13 101 12 [4,1,11,0,3,10,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step346736
  decide +kernel

theorem step346737 : Forces 13 101 13 [4,1,0,11,3,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346738 : Forces 13 101 13 [4,1,12,11,3,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346739 : Forces 13 101 13 [4,1,0,11,3,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step346740 : Forces 13 101 13 [4,1,0,11,3,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step249682 : Forces 13 101 12 [4,1,0,11,3,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step346737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346739⟩, True.intro⟩, step346740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346741 : Forces 13 101 13 [4,1,0,0,3,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346742 : Forces 13 101 13 [4,1,12,0,3,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346743 : Forces 13 101 13 [4,1,0,12,3,10,9,11,7,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346744 : Forces 13 101 13 [4,1,0,0,3,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step249683 : Forces 13 101 12 [4,1,0,0,3,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step346741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346742⟩, step346743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249684 : Forces 13 101 12 [4,1,0,0,3,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163065 : Forces 13 101 11 [4,1,0,0,3,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249681⟩, step249682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249683⟩, True.intro⟩, step249684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249685 : Forces 13 101 12 [4,1,0,0,3,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step402784 : Forces 13 101 14 [4,1,11,0,3,0,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402785 : Forces 13 101 14 [4,1,11,13,3,0,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step402786 : Forces 13 101 14 [4,1,11,0,3,13,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step402787 : Forces 13 101 14 [4,1,11,0,3,0,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step346745 : Forces 13 101 13 [4,1,11,0,3,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step402784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402785⟩, True.intro⟩, step402786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249686 : Forces 13 101 12 [4,1,11,0,3,0,9,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step346745
  decide +kernel

theorem step249687 : Forces 13 101 12 [4,1,0,11,3,0,9,10,7,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step346746 : Forces 13 101 13 [4,1,0,0,3,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346747 : Forces 13 101 13 [4,1,12,0,3,11,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346748 : Forces 13 101 13 [4,1,0,12,3,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346749 : Forces 13 101 13 [4,1,0,0,3,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step249688 : Forces 13 101 12 [4,1,0,0,3,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step346746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346747⟩, step346748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249689 : Forces 13 101 12 [4,1,0,0,3,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step163066 : Forces 13 101 11 [4,1,0,0,3,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step249685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249686⟩, step249687⟩, True.intro⟩, step249688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249690 : Forces 13 101 12 [4,1,0,0,3,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step249691 : Forces 13 101 12 [4,1,11,0,3,0,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step249692 : Forces 13 101 12 [4,1,0,11,3,0,9,0,7,10,6,2] [] Required := by
  refine priced 10003 [(721,p 0x32520e44831439882c518828c2),(180,p 0x2a4a0e3c731439882c518828c2),(631,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step249693 : Forces 13 101 12 [4,1,0,0,3,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step249694 : Forces 13 101 12 [4,1,0,0,3,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step163067 : Forces 13 101 11 [4,1,0,0,3,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step249690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249691⟩, step249692⟩, True.intro⟩, step249693⟩, True.intro⟩, step249694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97253 : Forces 13 101 10 [4,1,0,0,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163063⟩, step163064⟩, True.intro⟩, step163065⟩, True.intro⟩, step163066⟩, True.intro⟩, step163067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163068 : Forces 13 101 11 [4,1,0,0,3,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step163069 : Forces 13 101 11 [4,1,10,0,3,0,0,9,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step163070 : Forces 13 101 11 [4,1,0,10,3,0,0,9,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step249695 : Forces 13 101 12 [4,1,0,0,3,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249696 : Forces 13 101 12 [4,1,11,0,3,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step249697 : Forces 13 101 12 [4,1,0,11,3,10,0,9,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step249698 : Forces 13 101 12 [4,1,0,0,3,10,11,9,7,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step249699 : Forces 13 101 12 [4,1,0,0,3,10,0,9,7,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step163071 : Forces 13 101 11 [4,1,0,0,3,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step249695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249696⟩, step249697⟩, True.intro⟩, True.intro⟩, step249698⟩, True.intro⟩, True.intro⟩, step249699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249700 : Forces 13 101 12 [4,1,0,0,3,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249701 : Forces 13 101 12 [4,1,11,0,3,0,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step249702 : Forces 13 101 12 [4,1,0,11,3,0,10,9,7,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step249703 : Forces 13 101 12 [4,1,0,0,3,11,10,9,7,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step249704 : Forces 13 101 12 [4,1,0,0,3,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step163072 : Forces 13 101 11 [4,1,0,0,3,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step249700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249701⟩, step249702⟩, True.intro⟩, step249703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163073 : Forces 13 101 11 [4,1,0,0,3,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step97254 : Forces 13 101 10 [4,1,0,0,3,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step163068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163069⟩, step163070⟩, True.intro⟩, step163071⟩, step163072⟩, True.intro⟩, True.intro⟩, step163073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97255 : Forces 13 101 10 [4,1,0,0,3,0,0,0,7,9,6,2] [] Required := by
  refine priced 10002 [(741,p 0xca6890628f2c518828c2),(370,p 0x9a278e628d1c318818c2),(741,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47372 : Forces 13 101 9 [4,1,0,0,3,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step97249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97250⟩, step97251⟩, True.intro⟩, step97252⟩, step97253⟩, step97254⟩, True.intro⟩, step97255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20639 : Forces 13 101 8 [4,1,0,0,3,0,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47372
  decide +kernel

theorem step97256 : Forces 13 101 10 [4,1,0,0,3,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step97257 : Forces 13 101 10 [4,1,9,0,3,0,0,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x1544f3463142908)] ?_
  decide +kernel

theorem step97258 : Forces 13 101 10 [4,1,0,9,3,0,0,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1955344731439882c518828c2),(2,p 0x2689e318c)] ?_
  decide +kernel

theorem step97259 : Forces 13 101 10 [4,1,0,0,3,9,0,0,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x174d11ce60e728d1c318818c2),(1,p 0x1344739c58e18c4)] ?_
  decide +kernel

theorem step163074 : Forces 13 101 11 [4,1,0,0,3,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step163075 : Forces 13 101 11 [4,1,10,0,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step163076 : Forces 13 101 11 [4,1,0,10,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step163077 : Forces 13 101 11 [4,1,0,0,3,10,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step249705 : Forces 13 101 12 [4,1,0,0,3,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249706 : Forces 13 101 12 [4,1,11,0,3,0,9,10,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a503c63142908),(1,p 0x99294063182908),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step249707 : Forces 13 101 12 [4,1,0,11,3,0,9,10,0,7,6,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0524e44831439882c518828c2),(1250,p 0x12948d18c50e18c4),(417,p 0x25291a318a)] ?_
  decide +kernel

theorem step249708 : Forces 13 101 12 [4,1,0,0,3,11,9,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step249709 : Forces 13 101 12 [4,1,0,0,3,0,9,10,11,7,6,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163078 : Forces 13 101 11 [4,1,0,0,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step249705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249706⟩, step249707⟩, True.intro⟩, step249708⟩, True.intro⟩, True.intro⟩, step249709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163079 : Forces 13 101 11 [4,1,0,0,3,0,9,0,10,7,6,2] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97260 : Forces 13 101 10 [4,1,0,0,3,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163075⟩, step163076⟩, True.intro⟩, step163077⟩, True.intro⟩, step163078⟩, step163079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163080 : Forces 13 101 11 [4,1,0,0,3,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163081 : Forces 13 101 11 [4,1,10,0,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step163082 : Forces 13 101 11 [4,1,0,10,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step163083 : Forces 13 101 11 [4,1,0,0,3,10,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step249710 : Forces 13 101 12 [4,1,0,0,3,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249711 : Forces 13 101 12 [4,1,11,0,3,0,10,9,0,7,6,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step249712 : Forces 13 101 12 [4,1,0,11,3,0,10,9,0,7,6,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0524e44831439882c518828c2),(1250,p 0x12948d18c50e18c4),(417,p 0x25291a318a)] ?_
  decide +kernel

theorem step249713 : Forces 13 101 12 [4,1,0,0,3,11,10,9,0,7,6,2] [] Required := by
  refine priced 8 [(2,p 0xa92940b1c318818c2),(1,p 0x94a458e18c4),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step249714 : Forces 13 101 12 [4,1,0,0,3,0,10,9,11,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x990628f2c518828c2),(477,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step163084 : Forces 13 101 11 [4,1,0,0,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step249710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249711⟩, step249712⟩, True.intro⟩, step249713⟩, True.intro⟩, True.intro⟩, step249714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163085 : Forces 13 101 11 [4,1,0,0,3,0,0,9,10,7,6,2] [] Required := by
  refine priced 10002 [(75,p 0x2a990628f34518828c2),(298,p 0x2a990628f2c518828c2),(75,p 0x26990628f2c518828c2),(74,p 0x26890628f2c518828c2),(299,p 0x26890628d2c518828c2),(75,p 0x22890628d2c518818c2),(149,p 0x2278e628d1c318818c2),(373,p 0x2278e628b1c318818c2),(149,p 0x1e78c628b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step97261 : Forces 13 101 10 [4,1,0,0,3,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step163080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163081⟩, step163082⟩, True.intro⟩, step163083⟩, step163084⟩, True.intro⟩, step163085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97262 : Forces 13 101 10 [4,1,0,0,3,0,0,0,9,7,6,2] [] Required := by
  refine priced 10002 [(741,p 0xca6890628f2c518828c2),(370,p 0x9a278e628d1c318818c2),(741,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47373 : Forces 13 101 9 [4,1,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step97256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97257⟩, step97258⟩, True.intro⟩, step97259⟩, step97260⟩, step97261⟩, step97262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20640 : Forces 13 101 8 [4,1,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step47373
  decide +kernel

theorem step1074 : Forces 13 101 5 [0,1,4,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(88,p 0x32cb2cae992628f1c830c410d),(175,p 0x32cb2cae992628d18830a410b),(88,p 0x32cb2caa992628d18830a410b),(175,p 0x32cb2caa990628d18830a410b),(88,p 0x32cb2aa6890628d18830a410b),(877,p 0x196554d13c731458a4187),(351,p 0xcaa9a278c6307),(790,p 0x16b583)] ?_
  decide +kernel

theorem step1075 : Forces 13 101 5 [0,1,0,4,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(906,p 0x32cb2ca6990628731058a310b),(30,p 0x32cb29a2890628731058a310b),(146,p 0x32cae8a2890628731058a310b),(29,p 0x32cae8a278e628731058a310b),(263,p 0x196494a478c6305)] ?_
  decide +kernel

theorem step1076 : Forces 13 101 5 [0,1,0,0,3,4,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(215,p 0x32cb2ca649cc24e51e68c310d),(430,p 0x32cb2ca649cc20e51e58a310b),(968,p 0x32caa9a239cc1ce51a3863107),(107,p 0x32a92948739c3863105),(215,p 0x195494a43863105),(108,p 0x316b129485)] ?_
  decide +kernel

theorem step1077 : Forces 13 101 5 [0,1,0,0,3,0,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x32cb2a94839120c51e58a310b),(834,p 0x32caa992838f1cc5163863107),(1666,p 0x16b585)] ?_
  decide +kernel

theorem step1078 : Forces 13 101 5 [0,1,0,0,3,0,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(263,p 0x32cb2625055324c51e68c310b),(263,p 0x32cb2625055320c51e58a310b),(263,p 0x32cb262504d120c51e58a310b),(790,p 0x32ca64a5044f18c5163863107),(526,p 0x16b585)] ?_
  decide +kernel

theorem step1079 : Forces 13 101 5 [0,1,0,0,3,0,0,0,4,0,0,2] [] Required := by
  refine priced 10003 [(536,p 0x32c98a49955324c51e68c310b),(357,p 0x32c98a4954d11cc51a58a3109),(357,p 0x32c98a4934cf1cc5163863107),(60,p 0x18b58739c3863107),(119,p 0x316b0e7385)] ?_
  decide +kernel

theorem step1080 : Forces 13 101 5 [0,1,0,0,3,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d465955120c51e58a310b),(278,p 0x3262d455344f1cc5163863107),(278,p 0x3262d45513cf1cc5163863107),(278,p 0x3262d44d13cf18c5163863107),(277,p 0x21080c6305)] ?_
  decide +kernel

theorem step3462 : Forces 13 101 6 [0,1,0,0,3,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e58a310b),(1,p 0x196534d11cc51a4883109),(1,p 0x194d344f18c5163863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3463 : Forces 13 101 6 [5,1,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3464 : Forces 13 101 6 [0,1,5,0,3,0,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3465 : Forces 13 101 6 [0,1,0,5,3,0,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2caa992628731068a310b),(294,p 0xcb2ba6890628731058a310b),(294,p 0xcb2ba6890628631058a310b),(589,p 0x6554d13c73143863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step3466 : Forces 13 101 6 [0,1,0,0,3,5,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(61,p 0xcb2cb261cc30e51e78e310f),(106,p 0xcb2ca649cc24e51e78c310d),(580,p 0xcb2ca649cc20e51e58a310b),(228,p 0xcae9a239cc1ce51a3863107),(301,p 0x6534d11ce6163863107),(228,p 0x65344f1ce6163863107),(73,p 0x94a43863107),(3548,p 0x3)] ?_
  decide +kernel

theorem step3467 : Forces 13 101 6 [0,1,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xcb2c98839324c51e58a310b),(2,p 0xcb2a92839120c51e58a310b),(1,p 0xcb2992839120c51658a3107),(1,p 0xcaa992838f1cc5163863107),(1,p 0xcaa890838f1cc5163863107),(1,p 0x5),(14,p 0x3)] ?_
  decide +kernel

theorem step3468 : Forces 13 101 6 [0,1,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504d320c51e58a310b),(834,p 0xca64a5044f18c5163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step3469 : Forces 13 101 6 [0,1,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e68c310d),(123,p 0xc98a4994d324c51e68c310d),(247,p 0xc98a4994d324c51e68a310b),(618,p 0xc98a4934cf1cc5165863107),(4197,p 0x3)] ?_
  decide +kernel

theorem step3470 : Forces 13 101 6 [0,1,0,0,3,0,0,0,0,5,4,2] [] Required := by
  refine priced 10002 [(75,p 0x65955320c51e68a310b),(298,p 0x65955320c51e58a310b),(75,p 0x6594d320c51e58a310b),(74,p 0x6594d120c51e58a310b),(299,p 0x6594d120c51a58a310b),(75,p 0x65545120c51a58a3107),(149,p 0x55344f1cc51a3863107),(373,p 0x55144f1cc5163863107),(149,p 0x4d13cf18c5163863107),(75,p 0xe7385),(3358,p 0x3)] ?_
  decide +kernel

theorem step1081 : Forces 13 101 5 [0,1,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3463⟩, True.intro⟩, step3464⟩, step3465⟩, True.intro⟩, step3466⟩, step3467⟩, step3468⟩, step3469⟩, step3470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1082 : Forces 13 101 5 [0,1,0,0,0,3,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e58a310b),(1,p 0x6596534c839879a4883109),(1,p 0x6594d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9238 : Forces 13 101 7 [4,1,0,0,0,3,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9239 : Forces 13 101 7 [4,1,6,0,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(349,p 0x1965965528e62278c41862083102),(116,p 0x1965965324e62268c41862083102),(465,p 0xcb2aa688e730d24420c2104),(698,p 0xcaeaa688e730d24420c2104),(581,p 0x1955344f1ce61a2108),(582,p 0x1955344739c294a)] ?_
  decide +kernel

end Pure13L101
