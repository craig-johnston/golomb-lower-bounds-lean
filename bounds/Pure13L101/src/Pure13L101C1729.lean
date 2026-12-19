import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43449 : Forces 13 101 9 [1,0,7,0,0,0,6,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step153635 : Forces 13 101 11 [1,8,7,0,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step235176 : Forces 13 101 12 [1,8,7,10,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step330839 : Forces 13 101 13 [1,8,7,10,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step395309 : Forces 13 101 14 [1,8,7,10,11,12,6,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395310 : Forces 13 101 14 [1,8,7,10,11,12,6,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step395311 : Forces 13 101 14 [1,8,7,10,11,12,6,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330840 : Forces 13 101 13 [1,8,7,10,11,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395310⟩, True.intro⟩, step395311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330841 : Forces 13 101 13 [1,8,7,10,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step330842 : Forces 13 101 13 [1,8,7,10,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step235177 : Forces 13 101 12 [1,8,7,10,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330840⟩, True.intro⟩, step330841⟩, True.intro⟩, step330842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235178 : Forces 13 101 12 [1,8,7,10,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step235179 : Forces 13 101 12 [1,8,7,10,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step235180 : Forces 13 101 12 [1,8,7,10,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153636 : Forces 13 101 11 [1,8,7,10,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235177⟩, step235178⟩, True.intro⟩, step235179⟩, True.intro⟩, step235180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235181 : Forces 13 101 12 [1,8,7,0,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step330843 : Forces 13 101 13 [1,8,7,11,10,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330844 : Forces 13 101 13 [1,8,7,11,10,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step330845 : Forces 13 101 13 [1,8,7,11,10,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step330846 : Forces 13 101 13 [1,8,7,11,10,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step235182 : Forces 13 101 12 [1,8,7,11,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330844⟩, True.intro⟩, step330845⟩, True.intro⟩, step330846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330847 : Forces 13 101 13 [1,8,7,0,10,11,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330848 : Forces 13 101 13 [1,8,7,12,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step330849 : Forces 13 101 13 [1,8,7,0,10,11,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step330850 : Forces 13 101 13 [1,8,7,0,10,11,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235183 : Forces 13 101 12 [1,8,7,0,10,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330849⟩, True.intro⟩, step330850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235184 : Forces 13 101 12 [1,8,7,0,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step235185 : Forces 13 101 12 [1,8,7,0,10,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153637 : Forces 13 101 11 [1,8,7,0,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235182⟩, True.intro⟩, step235183⟩, True.intro⟩, step235184⟩, True.intro⟩, step235185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153638 : Forces 13 101 11 [1,8,7,0,0,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step153639 : Forces 13 101 11 [1,8,7,0,0,0,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step153640 : Forces 13 101 11 [1,8,7,0,0,0,6,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step90414 : Forces 13 101 10 [1,8,7,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153636⟩, step153637⟩, step153638⟩, True.intro⟩, step153639⟩, True.intro⟩, step153640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43450 : Forces 13 101 9 [1,8,7,0,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90414
  decide +kernel

theorem step90415 : Forces 13 101 10 [1,0,7,8,0,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step235186 : Forces 13 101 12 [1,9,7,8,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step330851 : Forces 13 101 13 [1,9,7,8,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330852 : Forces 13 101 13 [1,9,7,8,11,12,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step330853 : Forces 13 101 13 [1,9,7,8,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330854 : Forces 13 101 13 [1,9,7,8,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step235187 : Forces 13 101 12 [1,9,7,8,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330852⟩, True.intro⟩, step330853⟩, True.intro⟩, step330854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235188 : Forces 13 101 12 [1,9,7,8,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step235189 : Forces 13 101 12 [1,9,7,8,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step235190 : Forces 13 101 12 [1,9,7,8,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153641 : Forces 13 101 11 [1,9,7,8,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235187⟩, step235188⟩, True.intro⟩, step235189⟩, True.intro⟩, step235190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90416 : Forces 13 101 10 [1,9,7,8,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153641
  decide +kernel

theorem step153642 : Forces 13 101 11 [1,0,7,8,9,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step153643 : Forces 13 101 11 [1,10,7,8,9,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step153644 : Forces 13 101 11 [1,0,7,8,9,10,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153645 : Forces 13 101 11 [1,0,7,8,9,0,6,10,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step153646 : Forces 13 101 11 [1,0,7,8,9,0,6,0,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90417 : Forces 13 101 10 [1,0,7,8,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153644⟩, True.intro⟩, step153645⟩, True.intro⟩, step153646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90418 : Forces 13 101 10 [1,0,7,8,0,9,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step90419 : Forces 13 101 10 [1,0,7,8,0,0,6,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step90420 : Forces 13 101 10 [1,0,7,8,0,0,6,0,4,9,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step43451 : Forces 13 101 9 [1,0,7,8,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90416⟩, True.intro⟩, True.intro⟩, step90417⟩, step90418⟩, True.intro⟩, step90419⟩, True.intro⟩, step90420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90421 : Forces 13 101 10 [1,0,7,0,8,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step235191 : Forces 13 101 12 [1,9,7,0,8,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step330855 : Forces 13 101 13 [1,9,7,11,8,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330856 : Forces 13 101 13 [1,9,7,11,8,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step330857 : Forces 13 101 13 [1,9,7,11,8,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330858 : Forces 13 101 13 [1,9,7,11,8,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step235192 : Forces 13 101 12 [1,9,7,11,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330856⟩, True.intro⟩, step330857⟩, True.intro⟩, step330858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235193 : Forces 13 101 12 [1,9,7,0,8,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step235194 : Forces 13 101 12 [1,9,7,0,8,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step235195 : Forces 13 101 12 [1,9,7,0,8,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153647 : Forces 13 101 11 [1,9,7,0,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235192⟩, True.intro⟩, step235193⟩, True.intro⟩, step235194⟩, True.intro⟩, step235195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90422 : Forces 13 101 10 [1,9,7,0,8,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153647
  decide +kernel

theorem step153648 : Forces 13 101 11 [1,0,7,9,8,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step153649 : Forces 13 101 11 [1,10,7,9,8,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step153650 : Forces 13 101 11 [1,0,7,9,8,10,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153651 : Forces 13 101 11 [1,0,7,9,8,0,6,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step153652 : Forces 13 101 11 [1,0,7,9,8,0,6,0,4,10,3,2] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step90423 : Forces 13 101 10 [1,0,7,9,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153650⟩, True.intro⟩, step153651⟩, True.intro⟩, step153652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153653 : Forces 13 101 11 [1,0,7,0,8,9,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153654 : Forces 13 101 11 [1,10,7,0,8,9,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step153655 : Forces 13 101 11 [1,0,7,10,8,9,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step153656 : Forces 13 101 11 [1,0,7,0,8,9,6,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step153657 : Forces 13 101 11 [1,0,7,0,8,9,6,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90424 : Forces 13 101 10 [1,0,7,0,8,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153654⟩, True.intro⟩, step153655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153656⟩, True.intro⟩, step153657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90425 : Forces 13 101 10 [1,0,7,0,8,0,6,9,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step90426 : Forces 13 101 10 [1,0,7,0,8,0,6,0,4,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43452 : Forces 13 101 9 [1,0,7,0,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90422⟩, True.intro⟩, step90423⟩, True.intro⟩, step90424⟩, True.intro⟩, step90425⟩, True.intro⟩, step90426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90427 : Forces 13 101 10 [1,0,7,0,0,8,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step235196 : Forces 13 101 12 [1,9,7,0,0,8,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330859 : Forces 13 101 13 [1,9,7,11,0,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step395312 : Forces 13 101 14 [1,9,7,11,12,8,6,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395313 : Forces 13 101 14 [1,9,7,11,12,8,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step395314 : Forces 13 101 14 [1,9,7,11,12,8,6,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step330860 : Forces 13 101 13 [1,9,7,11,12,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395313⟩, True.intro⟩, step395314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330861 : Forces 13 101 13 [1,9,7,11,0,8,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330862 : Forces 13 101 13 [1,9,7,11,0,8,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step235197 : Forces 13 101 12 [1,9,7,11,0,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330860⟩, True.intro⟩, True.intro⟩, step330861⟩, True.intro⟩, step330862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330863 : Forces 13 101 13 [1,9,7,0,11,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330864 : Forces 13 101 13 [1,9,7,12,11,8,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step330865 : Forces 13 101 13 [1,9,7,0,11,8,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330866 : Forces 13 101 13 [1,9,7,0,11,8,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step235198 : Forces 13 101 12 [1,9,7,0,11,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330865⟩, True.intro⟩, step330866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235199 : Forces 13 101 12 [1,9,7,0,0,8,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step235200 : Forces 13 101 12 [1,9,7,0,0,8,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153658 : Forces 13 101 11 [1,9,7,0,0,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235197⟩, step235198⟩, True.intro⟩, True.intro⟩, step235199⟩, True.intro⟩, step235200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90428 : Forces 13 101 10 [1,9,7,0,0,8,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153658
  decide +kernel

theorem step90429 : Forces 13 101 10 [1,0,7,9,0,8,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153659 : Forces 13 101 11 [1,0,7,0,9,8,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153660 : Forces 13 101 11 [1,10,7,0,9,8,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step153661 : Forces 13 101 11 [1,0,7,10,9,8,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step153662 : Forces 13 101 11 [1,0,7,0,9,8,6,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153663 : Forces 13 101 11 [1,0,7,0,9,8,6,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step90430 : Forces 13 101 10 [1,0,7,0,9,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153660⟩, True.intro⟩, step153661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153662⟩, True.intro⟩, step153663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153664 : Forces 13 101 11 [1,0,7,0,0,8,6,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step330867 : Forces 13 101 13 [1,10,7,0,0,8,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step330868 : Forces 13 101 13 [1,10,7,12,0,8,6,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step448886 : Forces 13 101 17 [1,10,7,0,12,8,6,9,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448887 : Forces 13 101 17 [1,10,7,16,12,8,6,9,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step448888 : Forces 13 101 17 [1,10,7,0,12,8,6,9,4,16,3,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step443101 : Forces 13 101 16 [1,10,7,0,12,8,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step448886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428790 : Forces 13 101 15 [1,10,7,0,12,8,6,9,4,0,3,2] [] Required := by
  refine advance 6 8 ?_ step443101
  decide +kernel

theorem step395315 : Forces 13 101 14 [1,10,7,0,12,8,6,9,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step428790
  decide +kernel

theorem step330869 : Forces 13 101 13 [1,10,7,0,12,8,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395315
  decide +kernel

theorem step330870 : Forces 13 101 13 [1,10,7,0,0,8,6,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235201 : Forces 13 101 12 [1,10,7,0,0,8,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330868⟩, step330869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153665 : Forces 13 101 11 [1,10,7,0,0,8,6,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235201
  decide +kernel

theorem step153666 : Forces 13 101 11 [1,0,7,10,0,8,6,9,4,0,3,2] [] Required := by
  refine priced 10004 [(183,p 0xc98a48c520628e314626494820a31a3082),(1037,p 0x32629229481e314814a3122082),(487,p 0x14a50e1882)] ?_
  decide +kernel

theorem step153667 : Forces 13 101 11 [1,0,7,0,10,8,6,9,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153668 : Forces 13 101 11 [1,0,7,0,0,8,6,9,4,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step90431 : Forces 13 101 10 [1,0,7,0,0,8,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153665⟩, True.intro⟩, step153666⟩, step153667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90432 : Forces 13 101 10 [1,0,7,0,0,8,6,0,4,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43453 : Forces 13 101 9 [1,0,7,0,0,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90428⟩, True.intro⟩, step90429⟩, step90430⟩, True.intro⟩, True.intro⟩, step90431⟩, True.intro⟩, step90432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90433 : Forces 13 101 10 [1,0,7,0,0,0,6,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step235202 : Forces 13 101 12 [1,9,7,0,0,0,6,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step235203 : Forces 13 101 12 [1,9,7,11,0,0,6,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step235204 : Forces 13 101 12 [1,9,7,0,11,0,6,8,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c931478c41852082902),(834,p 0x63182108)] ?_
  decide +kernel

theorem step235205 : Forces 13 101 12 [1,9,7,0,0,11,6,8,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step235206 : Forces 13 101 12 [1,9,7,0,0,0,6,8,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153669 : Forces 13 101 11 [1,9,7,0,0,0,6,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step235202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235203⟩, step235204⟩, step235205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90434 : Forces 13 101 10 [1,9,7,0,0,0,6,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153669
  decide +kernel

theorem step90435 : Forces 13 101 10 [1,0,7,9,0,0,6,8,4,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x19314918a40c51c9a6394818a3162882),(357,p 0xc98a48a52099e294814a3122082),(268,p 0xf14a50e1882),(446,p 0xd14a50e1882)] ?_
  decide +kernel

theorem step90436 : Forces 13 101 10 [1,0,7,0,9,0,6,8,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step90437 : Forces 13 101 10 [1,0,7,0,0,9,6,8,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a40c51c528c4cf1883162882),(277,p 0xc98a48c520528e44d1483122082),(556,p 0x2c910830e1882),(833,p 0xb10840a1082)] ?_
  decide +kernel

theorem step90438 : Forces 13 101 10 [1,0,7,0,0,0,6,8,4,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step43454 : Forces 13 101 9 [1,0,7,0,0,0,6,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90434⟩, True.intro⟩, step90435⟩, step90436⟩, step90437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43455 : Forces 13 101 9 [1,0,7,0,0,0,6,0,4,8,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc9683913cf18830e1882),(334,p 0x990838f3cb10830e1882),(1666,p 0x26420e3cd14840e1882),(334,p 0x22420e3cd14840a1082)] ?_
  decide +kernel

theorem step19393 : Forces 13 101 8 [1,0,7,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43450⟩, True.intro⟩, step43451⟩, step43452⟩, step43453⟩, True.intro⟩, step43454⟩, True.intro⟩, step43455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43456 : Forces 13 101 9 [1,0,0,7,0,0,6,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step153670 : Forces 13 101 11 [1,8,0,7,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step235207 : Forces 13 101 12 [1,8,10,7,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step235208 : Forces 13 101 12 [1,8,10,7,11,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step235209 : Forces 13 101 12 [1,8,10,7,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step235210 : Forces 13 101 12 [1,8,10,7,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step235211 : Forces 13 101 12 [1,8,10,7,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153671 : Forces 13 101 11 [1,8,10,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235208⟩, step235209⟩, True.intro⟩, step235210⟩, True.intro⟩, step235211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235212 : Forces 13 101 12 [1,8,0,7,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330871 : Forces 13 101 13 [1,8,11,7,10,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330872 : Forces 13 101 13 [1,8,11,7,10,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step330873 : Forces 13 101 13 [1,8,11,7,10,0,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step330874 : Forces 13 101 13 [1,8,11,7,10,0,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step235213 : Forces 13 101 12 [1,8,11,7,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330872⟩, True.intro⟩, step330873⟩, True.intro⟩, step330874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235214 : Forces 13 101 12 [1,8,0,7,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step235215 : Forces 13 101 12 [1,8,0,7,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235216 : Forces 13 101 12 [1,8,0,7,10,0,6,0,4,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c7314318824318818c2),(1,p 0x1325071e318a24318818c2)] ?_
  decide +kernel

theorem step153672 : Forces 13 101 11 [1,8,0,7,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235213⟩, True.intro⟩, True.intro⟩, step235214⟩, True.intro⟩, step235215⟩, True.intro⟩, step235216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235217 : Forces 13 101 12 [1,8,0,7,0,10,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330875 : Forces 13 101 13 [1,8,11,7,0,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330876 : Forces 13 101 13 [1,8,11,7,12,10,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step330877 : Forces 13 101 13 [1,8,11,7,0,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330878 : Forces 13 101 13 [1,8,11,7,0,10,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step235218 : Forces 13 101 12 [1,8,11,7,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330876⟩, True.intro⟩, True.intro⟩, step330877⟩, True.intro⟩, step330878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330879 : Forces 13 101 13 [1,8,0,7,11,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330880 : Forces 13 101 13 [1,8,12,7,11,10,6,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step330881 : Forces 13 101 13 [1,8,0,7,11,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330882 : Forces 13 101 13 [1,8,0,7,11,10,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step235219 : Forces 13 101 12 [1,8,0,7,11,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330881⟩, True.intro⟩, step330882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330883 : Forces 13 101 13 [1,8,0,7,0,10,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330884 : Forces 13 101 13 [1,8,12,7,0,10,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step395316 : Forces 13 101 14 [1,8,0,7,12,10,6,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395317 : Forces 13 101 14 [1,8,13,7,12,10,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step395318 : Forces 13 101 14 [1,8,0,7,12,10,6,11,4,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step330885 : Forces 13 101 13 [1,8,0,7,12,10,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330886 : Forces 13 101 13 [1,8,0,7,0,10,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235220 : Forces 13 101 12 [1,8,0,7,0,10,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330884⟩, True.intro⟩, step330885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235221 : Forces 13 101 12 [1,8,0,7,0,10,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153673 : Forces 13 101 11 [1,8,0,7,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235218⟩, True.intro⟩, step235219⟩, True.intro⟩, True.intro⟩, step235220⟩, True.intro⟩, step235221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235222 : Forces 13 101 12 [1,8,0,7,0,0,6,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step235223 : Forces 13 101 12 [1,8,11,7,0,0,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step330887 : Forces 13 101 13 [1,8,0,7,11,0,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330888 : Forces 13 101 13 [1,8,12,7,11,0,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step330889 : Forces 13 101 13 [1,8,0,7,11,12,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step330890 : Forces 13 101 13 [1,8,0,7,11,0,6,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step235224 : Forces 13 101 12 [1,8,0,7,11,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330888⟩, True.intro⟩, True.intro⟩, step330889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330891 : Forces 13 101 13 [1,8,0,7,0,11,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330892 : Forces 13 101 13 [1,8,12,7,0,11,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step395319 : Forces 13 101 14 [1,8,0,7,12,11,6,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395320 : Forces 13 101 14 [1,8,13,7,12,11,6,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step395321 : Forces 13 101 14 [1,8,0,7,12,11,6,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step330893 : Forces 13 101 13 [1,8,0,7,12,11,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330894 : Forces 13 101 13 [1,8,0,7,0,11,6,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235225 : Forces 13 101 12 [1,8,0,7,0,11,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330892⟩, True.intro⟩, step330893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235226 : Forces 13 101 12 [1,8,0,7,0,0,6,10,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step153674 : Forces 13 101 11 [1,8,0,7,0,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235223⟩, True.intro⟩, step235224⟩, step235225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153675 : Forces 13 101 11 [1,8,0,7,0,0,6,0,4,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step90439 : Forces 13 101 10 [1,8,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153671⟩, True.intro⟩, step153672⟩, step153673⟩, True.intro⟩, step153674⟩, True.intro⟩, step153675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43457 : Forces 13 101 9 [1,8,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90439
  decide +kernel

theorem step90440 : Forces 13 101 10 [1,0,8,7,0,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step235227 : Forces 13 101 12 [1,9,8,7,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step235228 : Forces 13 101 12 [1,9,8,7,11,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step235229 : Forces 13 101 12 [1,9,8,7,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step235230 : Forces 13 101 12 [1,9,8,7,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step235231 : Forces 13 101 12 [1,9,8,7,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153676 : Forces 13 101 11 [1,9,8,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235228⟩, step235229⟩, True.intro⟩, step235230⟩, True.intro⟩, step235231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90441 : Forces 13 101 10 [1,9,8,7,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153676
  decide +kernel

theorem step153677 : Forces 13 101 11 [1,0,8,7,9,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step330895 : Forces 13 101 13 [1,10,8,7,9,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330896 : Forces 13 101 13 [1,10,8,7,9,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330897 : Forces 13 101 13 [1,10,8,7,9,0,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330898 : Forces 13 101 13 [1,10,8,7,9,0,6,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step235232 : Forces 13 101 12 [1,10,8,7,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330896⟩, True.intro⟩, step330897⟩, True.intro⟩, step330898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153678 : Forces 13 101 11 [1,10,8,7,9,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235232
  decide +kernel

theorem step153679 : Forces 13 101 11 [1,0,8,7,9,10,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step153680 : Forces 13 101 11 [1,0,8,7,9,0,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step153681 : Forces 13 101 11 [1,0,8,7,9,0,6,0,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90442 : Forces 13 101 10 [1,0,8,7,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153679⟩, True.intro⟩, step153680⟩, True.intro⟩, step153681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90443 : Forces 13 101 10 [1,0,8,7,0,9,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step90444 : Forces 13 101 10 [1,0,8,7,0,0,6,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step90445 : Forces 13 101 10 [1,0,8,7,0,0,6,0,4,9,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step43458 : Forces 13 101 9 [1,0,8,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90441⟩, True.intro⟩, True.intro⟩, step90442⟩, step90443⟩, True.intro⟩, step90444⟩, True.intro⟩, step90445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90446 : Forces 13 101 10 [1,0,0,7,8,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step235233 : Forces 13 101 12 [1,9,0,7,8,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330899 : Forces 13 101 13 [1,9,11,7,8,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330900 : Forces 13 101 13 [1,9,11,7,8,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step330901 : Forces 13 101 13 [1,9,11,7,8,0,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step330902 : Forces 13 101 13 [1,9,11,7,8,0,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step235234 : Forces 13 101 12 [1,9,11,7,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330900⟩, True.intro⟩, step330901⟩, True.intro⟩, step330902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330903 : Forces 13 101 13 [1,9,0,7,8,11,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330904 : Forces 13 101 13 [1,9,12,7,8,11,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step330905 : Forces 13 101 13 [1,9,0,7,8,11,6,12,4,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step330906 : Forces 13 101 13 [1,9,0,7,8,11,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235235 : Forces 13 101 12 [1,9,0,7,8,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330905⟩, True.intro⟩, step330906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235236 : Forces 13 101 12 [1,9,0,7,8,0,6,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step235237 : Forces 13 101 12 [1,9,0,7,8,0,6,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step153682 : Forces 13 101 11 [1,9,0,7,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235234⟩, True.intro⟩, True.intro⟩, step235235⟩, True.intro⟩, step235236⟩, True.intro⟩, step235237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90447 : Forces 13 101 10 [1,9,0,7,8,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153682
  decide +kernel

theorem step153683 : Forces 13 101 11 [1,0,9,7,8,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step330907 : Forces 13 101 13 [1,10,9,7,8,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330908 : Forces 13 101 13 [1,10,9,7,8,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step330909 : Forces 13 101 13 [1,10,9,7,8,0,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step330910 : Forces 13 101 13 [1,10,9,7,8,0,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step235238 : Forces 13 101 12 [1,10,9,7,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330908⟩, True.intro⟩, step330909⟩, True.intro⟩, step330910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153684 : Forces 13 101 11 [1,10,9,7,8,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235238
  decide +kernel

theorem step153685 : Forces 13 101 11 [1,0,9,7,8,10,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153686 : Forces 13 101 11 [1,0,9,7,8,0,6,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step153687 : Forces 13 101 11 [1,0,9,7,8,0,6,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step90448 : Forces 13 101 10 [1,0,9,7,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153685⟩, True.intro⟩, step153686⟩, True.intro⟩, step153687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90449 : Forces 13 101 10 [1,0,0,7,8,9,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90450 : Forces 13 101 10 [1,0,0,7,8,0,6,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step90451 : Forces 13 101 10 [1,0,0,7,8,0,6,0,4,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x64c41c99062873106962882),(3,p 0x4c941c78e628631058e1882)] ?_
  decide +kernel

theorem step43459 : Forces 13 101 9 [1,0,0,7,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90447⟩, step90448⟩, True.intro⟩, True.intro⟩, step90449⟩, True.intro⟩, step90450⟩, True.intro⟩, step90451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90452 : Forces 13 101 10 [1,0,0,7,0,8,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step235239 : Forces 13 101 12 [1,9,0,7,0,8,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330911 : Forces 13 101 13 [1,9,11,7,0,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330912 : Forces 13 101 13 [1,9,11,7,12,8,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step330913 : Forces 13 101 13 [1,9,11,7,0,8,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step330914 : Forces 13 101 13 [1,9,11,7,0,8,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step235240 : Forces 13 101 12 [1,9,11,7,0,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330912⟩, True.intro⟩, True.intro⟩, step330913⟩, True.intro⟩, step330914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330915 : Forces 13 101 13 [1,9,0,7,11,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330916 : Forces 13 101 13 [1,9,12,7,11,8,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step330917 : Forces 13 101 13 [1,9,0,7,11,8,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step330918 : Forces 13 101 13 [1,9,0,7,11,8,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step235241 : Forces 13 101 12 [1,9,0,7,11,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330917⟩, True.intro⟩, step330918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330919 : Forces 13 101 13 [1,9,0,7,0,8,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330920 : Forces 13 101 13 [1,9,12,7,0,8,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step330921 : Forces 13 101 13 [1,9,0,7,12,8,6,11,4,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step330922 : Forces 13 101 13 [1,9,0,7,0,8,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235242 : Forces 13 101 12 [1,9,0,7,0,8,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330920⟩, True.intro⟩, step330921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235243 : Forces 13 101 12 [1,9,0,7,0,8,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153688 : Forces 13 101 11 [1,9,0,7,0,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235240⟩, True.intro⟩, step235241⟩, True.intro⟩, True.intro⟩, step235242⟩, True.intro⟩, step235243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90453 : Forces 13 101 10 [1,9,0,7,0,8,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153688
  decide +kernel

theorem step90454 : Forces 13 101 10 [1,0,9,7,0,8,6,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153689 : Forces 13 101 11 [1,0,0,7,9,8,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330923 : Forces 13 101 13 [1,10,0,7,9,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330924 : Forces 13 101 13 [1,10,12,7,9,8,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step330925 : Forces 13 101 13 [1,10,0,7,9,8,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330926 : Forces 13 101 13 [1,10,0,7,9,8,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235244 : Forces 13 101 12 [1,10,0,7,9,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330925⟩, True.intro⟩, step330926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153690 : Forces 13 101 11 [1,10,0,7,9,8,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235244
  decide +kernel

theorem step153691 : Forces 13 101 11 [1,0,10,7,9,8,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step153692 : Forces 13 101 11 [1,0,0,7,9,8,6,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153693 : Forces 13 101 11 [1,0,0,7,9,8,6,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step90455 : Forces 13 101 10 [1,0,0,7,9,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153690⟩, step153691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153692⟩, True.intro⟩, step153693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90456 : Forces 13 101 10 [1,0,0,7,0,8,6,9,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90457 : Forces 13 101 10 [1,0,0,7,0,8,6,0,4,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43460 : Forces 13 101 9 [1,0,0,7,0,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90453⟩, step90454⟩, True.intro⟩, step90455⟩, True.intro⟩, True.intro⟩, step90456⟩, True.intro⟩, step90457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43461 : Forces 13 101 9 [1,0,0,7,0,0,6,8,4,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934c72906962882),(834,p 0x631838a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step43462 : Forces 13 101 9 [1,0,0,7,0,0,6,0,4,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0xc9683913c72905922082),(967,p 0x990838f34529048e1882),(968,p 0x890838f34529048a1082),(968,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step19394 : Forces 13 101 8 [1,0,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43457⟩, step43458⟩, True.intro⟩, step43459⟩, step43460⟩, True.intro⟩, step43461⟩, True.intro⟩, step43462⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
