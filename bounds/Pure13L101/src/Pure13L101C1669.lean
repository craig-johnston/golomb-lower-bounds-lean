import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42988 : Forces 13 101 9 [1,0,7,0,0,0,4,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step151852 : Forces 13 101 11 [1,8,7,0,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step232114 : Forces 13 101 12 [1,8,7,10,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step326753 : Forces 13 101 13 [1,8,7,10,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326754 : Forces 13 101 13 [1,8,7,10,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step326755 : Forces 13 101 13 [1,8,7,10,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step326756 : Forces 13 101 13 [1,8,7,10,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232115 : Forces 13 101 12 [1,8,7,10,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326754⟩, True.intro⟩, step326755⟩, True.intro⟩, step326756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232116 : Forces 13 101 12 [1,8,7,10,0,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step232117 : Forces 13 101 12 [1,8,7,10,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step232118 : Forces 13 101 12 [1,8,7,10,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151853 : Forces 13 101 11 [1,8,7,10,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232115⟩, step232116⟩, True.intro⟩, step232117⟩, True.intro⟩, step232118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232119 : Forces 13 101 12 [1,8,7,0,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step326757 : Forces 13 101 13 [1,8,7,11,10,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326758 : Forces 13 101 13 [1,8,7,11,10,12,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step326759 : Forces 13 101 13 [1,8,7,11,10,0,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326760 : Forces 13 101 13 [1,8,7,11,10,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232120 : Forces 13 101 12 [1,8,7,11,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326758⟩, True.intro⟩, step326759⟩, True.intro⟩, step326760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232121 : Forces 13 101 12 [1,8,7,0,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step232122 : Forces 13 101 12 [1,8,7,0,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232123 : Forces 13 101 12 [1,8,7,0,10,0,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151854 : Forces 13 101 11 [1,8,7,0,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232120⟩, True.intro⟩, step232121⟩, True.intro⟩, step232122⟩, True.intro⟩, step232123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232124 : Forces 13 101 12 [1,8,7,0,0,10,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step326761 : Forces 13 101 13 [1,8,7,11,0,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326762 : Forces 13 101 13 [1,8,7,11,12,10,4,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step326763 : Forces 13 101 13 [1,8,7,11,0,10,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326764 : Forces 13 101 13 [1,8,7,11,0,10,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232125 : Forces 13 101 12 [1,8,7,11,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326762⟩, True.intro⟩, True.intro⟩, step326763⟩, True.intro⟩, step326764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326765 : Forces 13 101 13 [1,8,7,0,11,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392955 : Forces 13 101 14 [1,8,7,12,11,10,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392956 : Forces 13 101 14 [1,8,7,12,11,10,4,13,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392957 : Forces 13 101 14 [1,8,7,12,11,10,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step326766 : Forces 13 101 13 [1,8,7,12,11,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392956⟩, True.intro⟩, step392957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326767 : Forces 13 101 13 [1,8,7,0,11,10,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step326768 : Forces 13 101 13 [1,8,7,0,11,10,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232126 : Forces 13 101 12 [1,8,7,0,11,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326767⟩, True.intro⟩, step326768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232127 : Forces 13 101 12 [1,8,7,0,0,10,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232128 : Forces 13 101 12 [1,8,7,0,0,10,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151855 : Forces 13 101 11 [1,8,7,0,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232125⟩, step232126⟩, True.intro⟩, True.intro⟩, step232127⟩, True.intro⟩, step232128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151856 : Forces 13 101 11 [1,8,7,0,0,0,4,10,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step151857 : Forces 13 101 11 [1,8,7,0,0,0,4,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89291 : Forces 13 101 10 [1,8,7,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151853⟩, step151854⟩, step151855⟩, True.intro⟩, step151856⟩, True.intro⟩, step151857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42989 : Forces 13 101 9 [1,8,7,0,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89291
  decide +kernel

theorem step89292 : Forces 13 101 10 [1,0,7,8,0,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step232129 : Forces 13 101 12 [1,9,7,8,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step326769 : Forces 13 101 13 [1,9,7,8,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326770 : Forces 13 101 13 [1,9,7,8,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326771 : Forces 13 101 13 [1,9,7,8,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326772 : Forces 13 101 13 [1,9,7,8,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232130 : Forces 13 101 12 [1,9,7,8,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326770⟩, True.intro⟩, step326771⟩, True.intro⟩, step326772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232131 : Forces 13 101 12 [1,9,7,8,0,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step232132 : Forces 13 101 12 [1,9,7,8,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step232133 : Forces 13 101 12 [1,9,7,8,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151858 : Forces 13 101 11 [1,9,7,8,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232130⟩, step232131⟩, True.intro⟩, step232132⟩, True.intro⟩, step232133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89293 : Forces 13 101 10 [1,9,7,8,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151858
  decide +kernel

theorem step151859 : Forces 13 101 11 [1,0,7,8,9,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step151860 : Forces 13 101 11 [1,10,7,8,9,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step151861 : Forces 13 101 11 [1,0,7,8,9,10,4,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151862 : Forces 13 101 11 [1,0,7,8,9,0,4,10,6,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151863 : Forces 13 101 11 [1,0,7,8,9,0,4,0,6,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89294 : Forces 13 101 10 [1,0,7,8,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151861⟩, True.intro⟩, step151862⟩, True.intro⟩, step151863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89295 : Forces 13 101 10 [1,0,7,8,0,9,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step89296 : Forces 13 101 10 [1,0,7,8,0,0,4,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step89297 : Forces 13 101 10 [1,0,7,8,0,0,4,0,6,9,3,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step42990 : Forces 13 101 9 [1,0,7,8,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89293⟩, True.intro⟩, True.intro⟩, step89294⟩, step89295⟩, True.intro⟩, step89296⟩, True.intro⟩, step89297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89298 : Forces 13 101 10 [1,0,7,0,8,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step232134 : Forces 13 101 12 [1,9,7,0,8,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step326773 : Forces 13 101 13 [1,9,7,11,8,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326774 : Forces 13 101 13 [1,9,7,11,8,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326775 : Forces 13 101 13 [1,9,7,11,8,0,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326776 : Forces 13 101 13 [1,9,7,11,8,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232135 : Forces 13 101 12 [1,9,7,11,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326774⟩, True.intro⟩, step326775⟩, True.intro⟩, step326776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326777 : Forces 13 101 13 [1,9,7,0,8,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326778 : Forces 13 101 13 [1,9,7,12,8,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step326779 : Forces 13 101 13 [1,9,7,0,8,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326780 : Forces 13 101 13 [1,9,7,0,8,11,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232136 : Forces 13 101 12 [1,9,7,0,8,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326779⟩, True.intro⟩, step326780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232137 : Forces 13 101 12 [1,9,7,0,8,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step232138 : Forces 13 101 12 [1,9,7,0,8,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151864 : Forces 13 101 11 [1,9,7,0,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232135⟩, True.intro⟩, step232136⟩, True.intro⟩, step232137⟩, True.intro⟩, step232138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89299 : Forces 13 101 10 [1,9,7,0,8,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151864
  decide +kernel

theorem step151865 : Forces 13 101 11 [1,0,7,9,8,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step151866 : Forces 13 101 11 [1,10,7,9,8,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step151867 : Forces 13 101 11 [1,0,7,9,8,10,4,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151868 : Forces 13 101 11 [1,0,7,9,8,0,4,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step151869 : Forces 13 101 11 [1,0,7,9,8,0,4,0,6,10,3,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step89300 : Forces 13 101 10 [1,0,7,9,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151867⟩, True.intro⟩, step151868⟩, True.intro⟩, step151869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151870 : Forces 13 101 11 [1,0,7,0,8,9,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151871 : Forces 13 101 11 [1,10,7,0,8,9,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step151872 : Forces 13 101 11 [1,0,7,10,8,9,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step151873 : Forces 13 101 11 [1,0,7,0,8,9,4,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step151874 : Forces 13 101 11 [1,0,7,0,8,9,4,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step89301 : Forces 13 101 10 [1,0,7,0,8,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151871⟩, True.intro⟩, step151872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151873⟩, True.intro⟩, step151874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89302 : Forces 13 101 10 [1,0,7,0,8,0,4,9,6,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step89303 : Forces 13 101 10 [1,0,7,0,8,0,4,0,6,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42991 : Forces 13 101 9 [1,0,7,0,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89299⟩, True.intro⟩, step89300⟩, True.intro⟩, step89301⟩, True.intro⟩, step89302⟩, True.intro⟩, step89303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89304 : Forces 13 101 10 [1,0,7,0,0,8,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step232139 : Forces 13 101 12 [1,9,7,0,0,8,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392958 : Forces 13 101 14 [1,9,7,11,0,8,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427514 : Forces 13 101 15 [1,9,7,11,13,8,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427515 : Forces 13 101 15 [1,9,7,11,13,8,4,14,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step427516 : Forces 13 101 15 [1,9,7,11,13,8,4,0,6,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step392959 : Forces 13 101 14 [1,9,7,11,13,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427515⟩, True.intro⟩, step427516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392960 : Forces 13 101 14 [1,9,7,11,0,8,4,13,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step392961 : Forces 13 101 14 [1,9,7,11,0,8,4,0,6,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326781 : Forces 13 101 13 [1,9,7,11,0,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392959⟩, True.intro⟩, True.intro⟩, step392960⟩, True.intro⟩, step392961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232140 : Forces 13 101 12 [1,9,7,11,0,8,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326781
  decide +kernel

theorem step392962 : Forces 13 101 14 [1,9,7,0,11,8,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427517 : Forces 13 101 15 [1,9,7,13,11,8,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427518 : Forces 13 101 15 [1,9,7,13,11,8,4,14,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step427519 : Forces 13 101 15 [1,9,7,13,11,8,4,0,6,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392963 : Forces 13 101 14 [1,9,7,13,11,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427518⟩, True.intro⟩, step427519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392964 : Forces 13 101 14 [1,9,7,0,11,8,4,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392965 : Forces 13 101 14 [1,9,7,0,11,8,4,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326782 : Forces 13 101 13 [1,9,7,0,11,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392964⟩, True.intro⟩, step392965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232141 : Forces 13 101 12 [1,9,7,0,11,8,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326782
  decide +kernel

theorem step232142 : Forces 13 101 12 [1,9,7,0,0,8,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step232143 : Forces 13 101 12 [1,9,7,0,0,8,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151875 : Forces 13 101 11 [1,9,7,0,0,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232140⟩, step232141⟩, True.intro⟩, True.intro⟩, step232142⟩, True.intro⟩, step232143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89305 : Forces 13 101 10 [1,9,7,0,0,8,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151875
  decide +kernel

theorem step89306 : Forces 13 101 10 [1,0,7,9,0,8,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step151876 : Forces 13 101 11 [1,0,7,0,9,8,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151877 : Forces 13 101 11 [1,10,7,0,9,8,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step151878 : Forces 13 101 11 [1,0,7,10,9,8,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step151879 : Forces 13 101 11 [1,0,7,0,9,8,4,10,6,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151880 : Forces 13 101 11 [1,0,7,0,9,8,4,0,6,10,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step89307 : Forces 13 101 10 [1,0,7,0,9,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151877⟩, True.intro⟩, step151878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151879⟩, True.intro⟩, step151880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89308 : Forces 13 101 10 [1,0,7,0,0,8,4,9,6,0,3,2] [] Required := by
  refine priced 10004 [(410,p 0x19314918a40c51c5a8c4d11c83162882),(574,p 0x3262923cb1083122082),(164,p 0x325a923cb10830e1882),(1311,p 0xb10840a1082)] ?_
  decide +kernel

theorem step89309 : Forces 13 101 10 [1,0,7,0,0,8,4,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42992 : Forces 13 101 9 [1,0,7,0,0,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89305⟩, True.intro⟩, step89306⟩, step89307⟩, True.intro⟩, True.intro⟩, step89308⟩, True.intro⟩, step89309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89310 : Forces 13 101 10 [1,0,7,0,0,0,4,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step232144 : Forces 13 101 12 [1,9,7,0,0,0,4,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step232145 : Forces 13 101 12 [1,9,7,11,0,0,4,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step392966 : Forces 13 101 14 [1,9,7,0,11,0,4,8,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step442694 : Forces 13 101 16 [1,9,7,13,11,0,4,8,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442695 : Forces 13 101 16 [1,9,7,13,11,15,4,8,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step442696 : Forces 13 101 16 [1,9,7,13,11,0,4,8,6,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step427520 : Forces 13 101 15 [1,9,7,13,11,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step442694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392967 : Forces 13 101 14 [1,9,7,13,11,0,4,8,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427520
  decide +kernel

theorem step392968 : Forces 13 101 14 [1,9,7,0,11,13,4,8,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step392969 : Forces 13 101 14 [1,9,7,0,11,0,4,8,6,13,3,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step326783 : Forces 13 101 13 [1,9,7,0,11,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step392966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392967⟩, True.intro⟩, step392968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232146 : Forces 13 101 12 [1,9,7,0,11,0,4,8,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326783
  decide +kernel

theorem step232147 : Forces 13 101 12 [1,9,7,0,0,11,4,8,6,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5286922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step232148 : Forces 13 101 12 [1,9,7,0,0,0,4,8,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151881 : Forces 13 101 11 [1,9,7,0,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step232144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232145⟩, step232146⟩, step232147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89311 : Forces 13 101 10 [1,9,7,0,0,0,4,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151881
  decide +kernel

theorem step151882 : Forces 13 101 11 [1,0,7,9,0,0,4,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step151883 : Forces 13 101 11 [1,10,7,9,0,0,4,8,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step151884 : Forces 13 101 11 [1,0,7,9,10,0,4,8,6,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151885 : Forces 13 101 11 [1,0,7,9,0,10,4,8,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step151886 : Forces 13 101 11 [1,0,7,9,0,0,4,8,6,10,3,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step89312 : Forces 13 101 10 [1,0,7,9,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step151882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151883⟩, True.intro⟩, True.intro⟩, step151884⟩, step151885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89313 : Forces 13 101 10 [1,0,7,0,9,0,4,8,6,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step89314 : Forces 13 101 10 [1,0,7,0,0,9,4,8,6,0,3,2] [] Required := by
  refine priced 10004 [(410,p 0x19314918a40c51c5a8c4d11c83162882),(574,p 0x3262923cb1083122082),(164,p 0x325a923cb10830e1882),(1311,p 0xb10840a1082)] ?_
  decide +kernel

theorem step89315 : Forces 13 101 10 [1,0,7,0,0,0,4,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42993 : Forces 13 101 9 [1,0,7,0,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step89310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89311⟩, True.intro⟩, step89312⟩, step89313⟩, step89314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42994 : Forces 13 101 9 [1,0,7,0,0,0,4,0,6,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19287 : Forces 13 101 8 [1,0,7,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42989⟩, True.intro⟩, step42990⟩, step42991⟩, step42992⟩, True.intro⟩, step42993⟩, True.intro⟩, step42994⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
