import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38387 : Forces 13 101 9 [1,0,6,0,0,0,3,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step141151 : Forces 13 101 11 [1,8,6,0,0,0,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step218818 : Forces 13 101 12 [1,8,6,10,0,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step311944 : Forces 13 101 13 [1,8,6,10,11,0,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311945 : Forces 13 101 13 [1,8,6,10,11,12,3,0,4,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step311946 : Forces 13 101 13 [1,8,6,10,11,0,3,12,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step311947 : Forces 13 101 13 [1,8,6,10,11,0,3,0,4,12,5,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step218819 : Forces 13 101 12 [1,8,6,10,11,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311945⟩, True.intro⟩, step311946⟩, True.intro⟩, step311947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218820 : Forces 13 101 12 [1,8,6,10,0,11,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218821 : Forces 13 101 12 [1,8,6,10,0,0,3,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step218822 : Forces 13 101 12 [1,8,6,10,0,0,3,0,4,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step141152 : Forces 13 101 11 [1,8,6,10,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218819⟩, step218820⟩, True.intro⟩, step218821⟩, True.intro⟩, step218822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218823 : Forces 13 101 12 [1,8,6,0,10,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311948 : Forces 13 101 13 [1,8,6,11,10,0,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311949 : Forces 13 101 13 [1,8,6,11,10,12,3,0,4,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step311950 : Forces 13 101 13 [1,8,6,11,10,0,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step311951 : Forces 13 101 13 [1,8,6,11,10,0,3,0,4,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step218824 : Forces 13 101 12 [1,8,6,11,10,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311949⟩, True.intro⟩, step311950⟩, True.intro⟩, step311951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218825 : Forces 13 101 12 [1,8,6,0,10,11,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218826 : Forces 13 101 12 [1,8,6,0,10,0,3,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step218827 : Forces 13 101 12 [1,8,6,0,10,0,3,0,4,11,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step141153 : Forces 13 101 11 [1,8,6,0,10,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218824⟩, True.intro⟩, step218825⟩, True.intro⟩, step218826⟩, True.intro⟩, step218827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218828 : Forces 13 101 12 [1,8,6,0,0,10,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step218829 : Forces 13 101 12 [1,8,6,11,0,10,3,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step311952 : Forces 13 101 13 [1,8,6,0,11,10,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311953 : Forces 13 101 13 [1,8,6,12,11,10,3,0,4,0,5,2] [] Required := by
  refine priced 9999 [(1304,p 0x3262924c941c4a0c),(435,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step311954 : Forces 13 101 13 [1,8,6,0,11,10,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step311955 : Forces 13 101 13 [1,8,6,0,11,10,3,0,4,12,5,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step218830 : Forces 13 101 12 [1,8,6,0,11,10,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311954⟩, True.intro⟩, step311955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218831 : Forces 13 101 12 [1,8,6,0,0,10,3,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step218832 : Forces 13 101 12 [1,8,6,0,0,10,3,0,4,11,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step141154 : Forces 13 101 11 [1,8,6,0,0,10,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218829⟩, step218830⟩, True.intro⟩, True.intro⟩, step218831⟩, True.intro⟩, step218832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141155 : Forces 13 101 11 [1,8,6,0,0,0,3,10,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step141156 : Forces 13 101 11 [1,8,6,0,0,0,3,0,4,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step80483 : Forces 13 101 10 [1,8,6,0,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141152⟩, step141153⟩, step141154⟩, True.intro⟩, step141155⟩, True.intro⟩, step141156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38388 : Forces 13 101 9 [1,8,6,0,0,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step80483
  decide +kernel

theorem step38389 : Forces 13 101 9 [1,0,6,8,0,0,3,0,4,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x32629264c41c9a639481ca3162882),(193,p 0x3262924c941c99e394814a3162882),(384,p 0x3262924c941c99e294814a3122082),(385,p 0x3262924c941c89e294814a3122082),(384,p 0x325a924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step80484 : Forces 13 101 10 [1,0,6,0,8,0,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218833 : Forces 13 101 12 [1,9,6,0,8,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311956 : Forces 13 101 13 [1,9,6,11,8,0,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311957 : Forces 13 101 13 [1,9,6,11,8,12,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311958 : Forces 13 101 13 [1,9,6,11,8,0,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311959 : Forces 13 101 13 [1,9,6,11,8,0,3,0,4,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step218834 : Forces 13 101 12 [1,9,6,11,8,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311957⟩, True.intro⟩, step311958⟩, True.intro⟩, step311959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311960 : Forces 13 101 13 [1,9,6,0,8,11,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311961 : Forces 13 101 13 [1,9,6,12,8,11,3,0,4,0,5,2] [] Required := by
  refine priced 9999 [(1304,p 0x3262924c941c4a0c),(435,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step311962 : Forces 13 101 13 [1,9,6,0,8,11,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311963 : Forces 13 101 13 [1,9,6,0,8,11,3,0,4,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step218835 : Forces 13 101 12 [1,9,6,0,8,11,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311962⟩, True.intro⟩, step311963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218836 : Forces 13 101 12 [1,9,6,0,8,0,3,11,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step218837 : Forces 13 101 12 [1,9,6,0,8,0,3,0,4,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step141157 : Forces 13 101 11 [1,9,6,0,8,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218834⟩, True.intro⟩, step218835⟩, True.intro⟩, step218836⟩, True.intro⟩, step218837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80485 : Forces 13 101 10 [1,9,6,0,8,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141157
  decide +kernel

theorem step80486 : Forces 13 101 10 [1,0,6,9,8,0,3,0,4,0,5,2] [] Required := by
  refine priced 10002 [(392,p 0x19314932620e4c8314398818c3162882),(686,p 0xc98a493250726398a1cc4162882),(197,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step141158 : Forces 13 101 11 [1,0,6,0,8,9,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141159 : Forces 13 101 11 [1,10,6,0,8,9,3,0,4,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141160 : Forces 13 101 11 [1,0,6,10,8,9,3,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141161 : Forces 13 101 11 [1,0,6,0,8,9,3,10,4,0,5,2] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step141162 : Forces 13 101 11 [1,0,6,0,8,9,3,0,4,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step80487 : Forces 13 101 10 [1,0,6,0,8,9,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141159⟩, True.intro⟩, step141160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141161⟩, True.intro⟩, step141162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80488 : Forces 13 101 10 [1,0,6,0,8,0,3,9,4,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c992628f1883162882),(513,p 0x294a10630910830e1882),(256,p 0x14a50910830e1882)] ?_
  decide +kernel

theorem step80489 : Forces 13 101 10 [1,0,6,0,8,0,3,0,4,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38390 : Forces 13 101 9 [1,0,6,0,8,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80485⟩, True.intro⟩, step80486⟩, True.intro⟩, step80487⟩, True.intro⟩, step80488⟩, True.intro⟩, step80489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80490 : Forces 13 101 10 [1,0,6,0,0,8,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step311964 : Forces 13 101 13 [1,9,6,0,0,8,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311965 : Forces 13 101 13 [1,9,6,12,0,8,3,0,4,0,5,2] [] Required := by
  refine priced 10000 [(870,p 0x3262924c941c4a0c3c72902946),(434,p 0x193149264a0e25061e3148),(435,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step383049 : Forces 13 101 14 [1,9,6,0,12,8,3,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383050 : Forces 13 101 14 [1,9,6,13,12,8,3,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step383051 : Forces 13 101 14 [1,9,6,0,12,8,3,13,4,0,5,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step383052 : Forces 13 101 14 [1,9,6,0,12,8,3,0,4,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step311966 : Forces 13 101 13 [1,9,6,0,12,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step383049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383051⟩, True.intro⟩, step383052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311967 : Forces 13 101 13 [1,9,6,0,0,8,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311968 : Forces 13 101 13 [1,9,6,0,0,8,3,0,4,12,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step218838 : Forces 13 101 12 [1,9,6,0,0,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311965⟩, step311966⟩, True.intro⟩, True.intro⟩, step311967⟩, True.intro⟩, step311968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141163 : Forces 13 101 11 [1,9,6,0,0,8,3,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step218838
  decide +kernel

theorem step80491 : Forces 13 101 10 [1,9,6,0,0,8,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141163
  decide +kernel

theorem step80492 : Forces 13 101 10 [1,0,6,9,0,8,3,0,4,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step141164 : Forces 13 101 11 [1,0,6,0,9,8,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141165 : Forces 13 101 11 [1,10,6,0,9,8,3,0,4,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141166 : Forces 13 101 11 [1,0,6,10,9,8,3,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141167 : Forces 13 101 11 [1,0,6,0,9,8,3,10,4,0,5,2] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step141168 : Forces 13 101 11 [1,0,6,0,9,8,3,0,4,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step80493 : Forces 13 101 10 [1,0,6,0,9,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141165⟩, True.intro⟩, step141166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141167⟩, True.intro⟩, step141168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80494 : Forces 13 101 10 [1,0,6,0,0,8,3,9,4,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0xc98a48c520628e4cf1883162882),(769,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step80495 : Forces 13 101 10 [1,0,6,0,0,8,3,0,4,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38391 : Forces 13 101 9 [1,0,6,0,0,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80491⟩, True.intro⟩, step80492⟩, step80493⟩, True.intro⟩, True.intro⟩, step80494⟩, True.intro⟩, step80495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38392 : Forces 13 101 9 [1,0,6,0,0,0,3,8,4,0,5,2] [] Required := by
  refine priced 10000 [(625,p 0x326292314818a3934cf1883162882),(125,p 0x326292314818a39344d1483162882),(708,p 0x14a5112c910830e1882),(292,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step38393 : Forces 13 101 9 [1,0,6,0,0,0,3,0,4,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17257 : Forces 13 101 8 [1,0,6,0,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step38387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38388⟩, True.intro⟩, step38389⟩, step38390⟩, step38391⟩, True.intro⟩, step38392⟩, True.intro⟩, step38393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8025 : Forces 13 101 7 [1,0,6,0,0,0,3,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17257
  decide +kernel

theorem step38394 : Forces 13 101 9 [1,0,0,6,0,0,3,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step141169 : Forces 13 101 11 [1,8,0,6,0,0,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218839 : Forces 13 101 12 [1,8,10,6,0,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step218840 : Forces 13 101 12 [1,8,10,6,11,0,3,0,4,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step218841 : Forces 13 101 12 [1,8,10,6,0,11,3,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step218842 : Forces 13 101 12 [1,8,10,6,0,0,3,11,4,0,5,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step218843 : Forces 13 101 12 [1,8,10,6,0,0,3,0,4,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step141170 : Forces 13 101 11 [1,8,10,6,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218840⟩, step218841⟩, True.intro⟩, step218842⟩, True.intro⟩, step218843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218844 : Forces 13 101 12 [1,8,0,6,10,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218845 : Forces 13 101 12 [1,8,11,6,10,0,3,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c73143988),(1,p 0x1931492a4a0e4c73143988)] ?_
  decide +kernel

theorem step218846 : Forces 13 101 12 [1,8,0,6,10,11,3,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step218847 : Forces 13 101 12 [1,8,0,6,10,0,3,11,4,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step218848 : Forces 13 101 12 [1,8,0,6,10,0,3,0,4,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step141171 : Forces 13 101 11 [1,8,0,6,10,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218845⟩, True.intro⟩, True.intro⟩, step218846⟩, True.intro⟩, step218847⟩, True.intro⟩, step218848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141172 : Forces 13 101 11 [1,8,0,6,0,10,3,0,4,0,5,2] [] Required := by
  refine priced 10003 [(476,p 0x1931492e520e25061e39482c418820c2),(953,p 0x193149264a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step218849 : Forces 13 101 12 [1,8,0,6,0,0,3,10,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step218850 : Forces 13 101 12 [1,8,11,6,0,0,3,10,4,0,5,2] [] Required := by
  refine collision 2 4 6 9 17 ?_
  decide +kernel

theorem step218851 : Forces 13 101 12 [1,8,0,6,11,0,3,10,4,0,5,2] [] Required := by
  refine collision 3 5 6 9 17 ?_
  decide +kernel

theorem step218852 : Forces 13 101 12 [1,8,0,6,0,11,3,10,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step218853 : Forces 13 101 12 [1,8,0,6,0,0,3,10,4,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141173 : Forces 13 101 11 [1,8,0,6,0,0,3,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step218849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218850⟩, True.intro⟩, step218851⟩, step218852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141174 : Forces 13 101 11 [1,8,0,6,0,0,3,0,4,10,5,2] [] Required := by
  refine priced 10001 [(106,p 0x64c41c9a239482c518828c2),(107,p 0x64b41c99e39482c518828c2),(106,p 0x64b41c99e39482c418820c2),(958,p 0x54941c89e39482c418820c2),(106,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step80496 : Forces 13 101 10 [1,8,0,6,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141170⟩, True.intro⟩, step141171⟩, step141172⟩, True.intro⟩, step141173⟩, True.intro⟩, step141174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38395 : Forces 13 101 9 [1,8,0,6,0,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step80496
  decide +kernel

theorem step80497 : Forces 13 101 10 [1,0,8,6,0,0,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step218854 : Forces 13 101 12 [1,9,8,6,0,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step218855 : Forces 13 101 12 [1,9,8,6,11,0,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step218856 : Forces 13 101 12 [1,9,8,6,0,11,3,0,4,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step218857 : Forces 13 101 12 [1,9,8,6,0,0,3,11,4,0,5,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step218858 : Forces 13 101 12 [1,9,8,6,0,0,3,0,4,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step141175 : Forces 13 101 11 [1,9,8,6,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218855⟩, step218856⟩, True.intro⟩, step218857⟩, True.intro⟩, step218858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80498 : Forces 13 101 10 [1,9,8,6,0,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141175
  decide +kernel

theorem step80499 : Forces 13 101 10 [1,0,8,6,9,0,3,0,4,0,5,2] [] Required := by
  refine priced 10002 [(392,p 0x19314932620e4c8314398818c3162882),(686,p 0xc98a493250726398a1cc4162882),(197,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step80500 : Forces 13 101 10 [1,0,8,6,0,9,3,0,4,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80501 : Forces 13 101 10 [1,0,8,6,0,0,3,9,4,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c9a6394818a3162882),(513,p 0x14a51114a50e1882),(256,p 0x529414a50e1882)] ?_
  decide +kernel

theorem step80502 : Forces 13 101 10 [1,0,8,6,0,0,3,0,4,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step38396 : Forces 13 101 9 [1,0,8,6,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80498⟩, True.intro⟩, True.intro⟩, step80499⟩, step80500⟩, True.intro⟩, step80501⟩, True.intro⟩, step80502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80503 : Forces 13 101 10 [1,0,0,6,8,0,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step218859 : Forces 13 101 12 [1,9,0,6,8,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218860 : Forces 13 101 12 [1,9,11,6,8,0,3,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c73143988),(1,p 0x1931492a4a0e4c73143988)] ?_
  decide +kernel

theorem step218861 : Forces 13 101 12 [1,9,0,6,8,11,3,0,4,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218862 : Forces 13 101 12 [1,9,0,6,8,0,3,11,4,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step218863 : Forces 13 101 12 [1,9,0,6,8,0,3,0,4,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x32620e4c8314398834518828c2),(3,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step141176 : Forces 13 101 11 [1,9,0,6,8,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218860⟩, True.intro⟩, True.intro⟩, step218861⟩, True.intro⟩, step218862⟩, True.intro⟩, step218863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80504 : Forces 13 101 10 [1,9,0,6,8,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141176
  decide +kernel

theorem step80505 : Forces 13 101 10 [1,0,9,6,8,0,3,0,4,0,5,2] [] Required := by
  refine priced 10002 [(392,p 0x19314932620e4c8314398818c3162882),(686,p 0xc98a493250726398a1cc4162882),(197,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step80506 : Forces 13 101 10 [1,0,0,6,8,9,3,0,4,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0xc98a49525071283084146922082),(384,p 0x64c524a9283894184922082),(385,p 0x64c52499283894184922082),(384,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step80507 : Forces 13 101 10 [1,0,0,6,8,0,3,9,4,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step80508 : Forces 13 101 10 [1,0,0,6,8,0,3,0,4,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step38397 : Forces 13 101 9 [1,0,0,6,8,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80504⟩, step80505⟩, True.intro⟩, True.intro⟩, step80506⟩, True.intro⟩, step80507⟩, True.intro⟩, step80508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38398 : Forces 13 101 9 [1,0,0,6,0,8,3,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step38399 : Forces 13 101 9 [1,0,0,6,0,0,3,8,4,0,5,2] [] Required := by
  refine priced 9998 [(408,p 0x326292314818a3974c92907962882),(204,p 0x326292314818a3934472905962882),(204,p 0x19314918a4133c72905962882),(1735,p 0x38a1082)] ?_
  decide +kernel

theorem step38400 : Forces 13 101 9 [1,0,0,6,0,0,3,0,4,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x992838f3c529048e1882)] ?_
  decide +kernel

theorem step17258 : Forces 13 101 8 [1,0,0,6,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step38394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38395⟩, step38396⟩, True.intro⟩, step38397⟩, step38398⟩, True.intro⟩, step38399⟩, True.intro⟩, step38400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8026 : Forces 13 101 7 [1,0,0,6,0,0,3,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17258
  decide +kernel

end Pure13L101
